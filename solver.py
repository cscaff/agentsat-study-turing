"""Team Turing CDCL SAT solver (Amaranth).

See NOTES.md for the design description. Interface: see design.py / README.

Summary:
  * literals are encoded lit = 2*var + neg (var 1..MAXV)
  * clause arena (BRAM, 18-bit words), clause at address c:
        c+0 header {learned[17], lbd[13:17], len[0:13]}
        c+1 next pointer for watch slot 0     (pointer = c<<1 | slot, 0 = null)
        c+2 next pointer for watch slot 1
        c+3 lit0 (watched), c+4 lit1 (watched), c+5.. other literals
    watch lists are singly linked lists through the clauses, heads in `head`.
  * 1UIP conflict analysis, LBD, VMTF decision queue, phase saving,
    Luby restarts, LBD-halving clause DB reduction with arena compaction.
  * unit clauses are stored in the trail during loading and asserted at start.
"""

import os
from amaranth import Array, Cat, Const, Elaboratable, Module, Mux, Signal, signed, unsigned
from amaranth.lib.memory import Memory

VB = 12                 # variable index bits
MAXV = (1 << VB) - 1    # 4095
NV = 1 << VB            # per-variable memory depth
LB = VB + 1             # literal bits
AB = 16                 # arena address bits
AS = 1 << AB            # arena words
PB = AB + 1             # watch pointer bits (address + slot)
AW = 18                 # arena word width
ASTART = 4              # first clause address (0 is the null pointer)
LENB = 13               # clause length bits in header
CB = 32                 # counter bits
LUBY_UNIT_SHIFT = 7     # restart unit = 128 conflicts
REDUCE_FIRST = 2000
REDUCE_INC = 300

# info codes
INFO_OVERFLOW = 1
INFO_NOROOM = 2

_STATES = """
CLEAR IDLE LD_HDR LD_END LK0 LK1 LK2 LK3
INITQ U_RD U_VAL U_CHK
P_NEXT P_HEAD P_HEAD2 W_START W1 W2 W3 SCAN W_FOUND W_F2 W_F3 W_F4 W_NOREP
A_INIT A_CL A_CL2 A_LIT A_LIT2 A_LIT3 A_LIT4 A_TRAIL A_T2 A_T3 A_T4
A_CLR A_SW A_SW2
B_RD B_1 B_2 B_3 B_4
BT0 BT1 BT_LOOP
L_0 L_1 POST RS_1
R_HIST R_HIST2 R_THR R_HEADS R_WALK R_W2 R_COPY R_LNK R_END
D_0 D_1
DBG0 DBG1 WD0 WD1 IV0 IV1 IV2 IV3 IV4 IV5 FC0 FC1 FC2 FC3 FC4 SAT UNSAT GIVEUP REJECT HALT
""".split()
S = type("S", (), {name: i for i, name in enumerate(_STATES)})
SB = 7


class Solver(Elaboratable):
    # Largest instance we can hold. The arena check at load rejects anything
    # that does not actually fit (REJECTED counts as unsolved, not wrong).
    max_vars = MAXV
    max_clauses = 60000
    max_lits = 60000
    reduce_first = REDUCE_FIRST
    reduce_inc = REDUCE_INC
    arena_limit = AS
    astart = ASTART

    def __init__(self):
        # From the shell.
        self.start = Signal()
        self.abort = Signal()
        self.nvars = Signal(32)
        self.nclauses = Signal(32)
        self.nlits = Signal(32)
        self.load_valid = Signal()
        self.load_data = Signal(signed(32))
        self.model_addr = Signal(32)
        # To the shell.
        self.idle = Signal()
        self.load_ready = Signal()
        self.done = Signal()
        self.rejected = Signal()
        self.result = Signal(2)
        self.info = Signal(32)
        self.model_val = Signal()

    def elaborate(self, platform):
        m = Module()

        def mem(name, width, depth):
            mm = Memory(shape=unsigned(width), depth=depth, init=[])
            m.submodules[name] = mm
            return mm.read_port(), mm.write_port()

        ar, aw = mem("arena", AW, AS)
        hr, hw = mem("head", PB, 2 * NV)
        vr, vw = mem("val", 2, NV)        # {assigned, value}
        phr, phw = mem("phase", 1, NV)
        lvr, lvw = mem("level", VB, NV)
        rsr, rsw = mem("reason", AB, NV)
        tr, tw = mem("trail", LB, NV)
        tlr, tlw = mem("trail_lim", VB + 1, NV)
        snr, snw = mem("seen", 1, NV)
        lmr, lmw = mem("lvlmark", 16, NV)
        bbr, bbw = mem("bumpbuf", VB, NV)
        qpr, qpw = mem("qprev", VB, NV)
        qnr, qnw = mem("qnext", VB, NV)
        str_, stw = mem("stamp", CB, NV)

        if getattr(self, "dbg_sh", 0):
            shr, shw = mem("shadow", AW, AS)
        st = Signal(SB, init=S.CLEAR)
        dirty = Signal()
        start_pend = Signal()

        nvars = Signal(VB)
        m.d.comb += nvars.eq(self.nvars[:VB])
        if hasattr(self, "dbg_st"):
            m.d.comb += self.dbg_st.eq(st)

        # ---------------- helpers ----------------
        def var(l):
            return l[1:LB]

        def lit_true(l, v):
            return v[1] & (v[0] ^ l[0])

        def lit_false(l, v):
            return v[1] & ~(v[0] ^ l[0])

        # ---------------- registers ----------------
        free = Signal(AB + 1)
        orig_end = Signal(AB + 1)
        trail_len = Signal(VB + 1)
        qhead = Signal(VB + 1)
        dl = Signal(VB + 1)
        nunits = Signal(VB + 1)
        ui = Signal(VB + 1)
        empty = Signal()
        ovf = Signal()

        # loading
        ld_c = Signal(AB + 1, init=ASTART)
        ld_len = Signal(LENB + 1)
        ld_l0 = Signal(LB)
        ld_l1 = Signal(LB)

        # link subroutine
        lk_c = Signal(AB)
        lk_l0 = Signal(LB)
        lk_l1 = Signal(LB)
        lk_ret = Signal(SB)

        # propagation
        fl = Signal(LB)          # false literal whose watch list we walk
        cur = Signal(PB)
        nxt = Signal(PB)
        prev_head = Signal()     # previous link location is head[fl]
        prev_addr = Signal(AB)   # else arena[prev_addr]
        other = Signal(LB)
        other_v = Signal(2)
        clen = Signal(LENB)
        cc = Signal(AB)          # current clause address
        cs = Signal()            # current slot
        m.d.comb += [cc.eq(cur[1:]), cs.eq(cur[0])]
        ki = Signal(LENB + 1)
        b_v = Signal()
        b_k = Signal(LENB)
        c_v = Signal()
        c_k = Signal(LENB)
        c_lit = Signal(LB)
        fq = Signal(LB)
        fk = Signal(LENB)
        hq = Signal(PB)

        # analysis
        confl = Signal(AB)
        cl = Signal(AB)
        al_len = Signal(LENB)
        ak = Signal(LENB + 1)
        aq = Signal(LB)
        pvar = Signal(VB)
        counter = Signal(VB + 1)
        lidx = Signal(VB + 1)
        btl = Signal(VB + 1)
        bt_pos = Signal(VB + 1)
        bt_lit = Signal(LB)
        lit1 = Signal(LB)
        uip = Signal(LB)
        ti = Signal(VB + 1)
        alvl = Signal(VB)
        lbd = Signal(VB + 1)
        lbd_stamp = Signal(16)
        nbump = Signal(VB + 1)
        bi = Signal(VB + 1)
        bu = Signal(VB)
        bpu = Signal(VB)
        bnu = Signal(VB)
        tv = Signal(LB)

        # VMTF
        qlast = Signal(VB)
        search = Signal(VB)
        search_stamp = Signal(CB)
        stamp_ctr = Signal(CB)
        iq = Signal(VB + 1)

        # backtrack
        bt_ret = Signal(SB)
        tpos = Signal(VB + 1)
        bn = Signal(VB + 1)
        bti = Signal(VB + 1)
        bb_v = Signal()
        bc_v = Signal()
        bc_var = Signal(VB)

        # restarts / reduce
        rs_cnt = Signal(CB)
        lu_u = Signal(CB)
        lu_v = Signal(CB)
        rd_cnt = Signal(CB)
        rd_lim = Signal(CB)
        nlearned = Signal(AB + 1)
        hist = Array(Signal(AB + 1, name=f"hist{i}") for i in range(16))
        rt_j = Signal(5)
        cum = Signal(AB + 2)
        thr = Signal(4)
        quota = Signal(AB + 2)
        thr_found = Signal()
        eqdel = Signal(AB + 2)
        kept = Signal(AB + 1)
        ra = Signal(AB + 1)
        src = Signal(AB + 1)
        dst = Signal(AB + 1)
        rlen = Signal(LENB)
        rhdr = Signal(AW)
        cp_n = Signal(LENB + 1)
        cj = Signal(LENB + 1)
        cb_v = Signal()
        cb_j = Signal(LENB)
        hi = Signal(VB + 2)
        n_confl = Signal(CB)
        clr = Signal(VB + 2)

        last_chk = Signal(CB)
        fc_cnt = Signal(12)
        iv_a = Signal(AB + 1)
        iv_len = Signal(LENB)
        iv_l0 = Signal(LB)
        iv_l1 = Signal(LB)
        iv_v0 = Signal(2)
        room_ok = Signal()
        m.d.comb += room_ok.eq((free + nvars + 8) < self.arena_limit)
        rs_lim = Signal(CB + LUBY_UNIT_SHIFT)
        m.d.comb += rs_lim.eq(lu_v << LUBY_UNIT_SHIFT)
        must_reduce = Signal()
        m.d.comb += must_reduce.eq((rd_cnt >= rd_lim) | ~room_ok)

        # ---------------- outputs ----------------
        result = Signal(2)
        info = Signal(32)
        m.d.comb += [
            self.idle.eq(((st == S.IDLE) | (st == S.CLEAR)) & ~dirty),
            self.load_ready.eq(st == S.IDLE),
            self.result.eq(result),
            self.info.eq(info),
            self.model_val.eq(vr.data[0]),
            self.done.eq(0),
            self.rejected.eq(0),
        ]

        # default write enables off
        for wp in (aw, hw, vw, phw, lvw, rsw, tw, tlw, snw, lmw, bbw, qpw, qnw, stw):
            m.d.comb += wp.en.eq(0)

        # enqueue helper (combinational writes + trail_len increment)
        def enqueue(l, level, reason):
            m.d.comb += [
                vw.addr.eq(var(l)), vw.data.eq(Cat(~l[0], 1)), vw.en.eq(1),
                lvw.addr.eq(var(l)), lvw.data.eq(level), lvw.en.eq(1),
                rsw.addr.eq(var(l)), rsw.data.eq(reason), rsw.en.eq(1),
                tw.addr.eq(trail_len), tw.data.eq(l), tw.en.eq(1),
            ]
            m.d.sync += trail_len.eq(trail_len + 1)

        # load literal decode
        d = self.load_data
        dneg = d[31]
        dabs = Signal(32)
        m.d.comb += dabs.eq(Mux(dneg, -d, d))
        dlit = Signal(LB)
        m.d.comb += dlit.eq(Cat(dneg, dabs[:VB]))

        # start latch
        with m.If(self.start):
            m.d.sync += start_pend.eq(1)

        # ---------------- main FSM ----------------
        with m.Switch(st):
            # ---------- clear all instance state ----------
            with m.Case(S.CLEAR):
                m.d.comb += [
                    hw.addr.eq(clr), hw.data.eq(0), hw.en.eq(1),
                    vw.addr.eq(clr), vw.data.eq(0), vw.en.eq(1),
                    phw.addr.eq(clr), phw.data.eq(0), phw.en.eq(1),
                    snw.addr.eq(clr), snw.data.eq(0), snw.en.eq(1),
                    lmw.addr.eq(clr), lmw.data.eq(0), lmw.en.eq(1),
                ]
                m.d.sync += clr.eq(clr + 1)
                with m.If(clr == 2 * NV - 1):
                    m.d.sync += st.eq(S.IDLE)
                # reset all registers
                m.d.sync += [
                    free.eq(self.astart), orig_end.eq(self.astart), trail_len.eq(0),
                    qhead.eq(0), dl.eq(0), nunits.eq(0), empty.eq(0),
                    ovf.eq(0), ld_c.eq(self.astart), ld_len.eq(0), result.eq(0),
                    info.eq(0), lbd_stamp.eq(0), n_confl.eq(0),
                ]

            # ---------- idle / loading ----------
            with m.Case(S.IDLE):
                with m.If(self.load_valid):
                    m.d.sync += dirty.eq(1)
                    with m.If(d != 0):
                        m.d.comb += [
                            aw.addr.eq(ld_c + 3 + ld_len), aw.data.eq(dlit),
                            aw.en.eq((ld_c + 3 + ld_len) < AS),
                        ]
                        if getattr(self, "dbg_sh", 0):
                            m.d.comb += [shw.addr.eq(ld_c + 3 + ld_len), shw.data.eq(dlit), shw.en.eq(1)]
                        with m.If(((ld_c + 3 + ld_len) >= AS) | (ld_len >= (1 << LENB) - 2)
                                  | (dabs[:VB] == 0) | (dabs[VB:] != 0)):
                            m.d.sync += ovf.eq(1)
                        with m.Else():
                            m.d.sync += ld_len.eq(ld_len + 1)
                        with m.If(ld_len == 0):
                            m.d.sync += ld_l0.eq(dlit)
                        with m.If(ld_len == 1):
                            m.d.sync += ld_l1.eq(dlit)
                    with m.Else():
                        with m.If(ld_len == 0):
                            m.d.sync += empty.eq(1)
                        with m.Elif(ld_len == 1):
                            with m.If(nunits >= NV - 1):
                                m.d.sync += ovf.eq(1)
                            with m.Else():
                                m.d.comb += [tw.addr.eq(nunits), tw.data.eq(ld_l0), tw.en.eq(1)]
                                m.d.sync += nunits.eq(nunits + 1)
                            m.d.sync += ld_len.eq(0)
                        with m.Else():
                            m.d.sync += st.eq(S.LD_HDR)
                with m.Elif(start_pend | self.start):
                    m.d.sync += [start_pend.eq(0), dirty.eq(1)]
                    with m.If(ovf):
                        m.d.sync += [st.eq(S.REJECT), info.eq(INFO_OVERFLOW)]
                    with m.Elif(empty):
                        m.d.sync += st.eq(S.UNSAT)
                    with m.Else():
                        m.d.sync += [
                            st.eq(S.INITQ), iq.eq(1), free.eq(ld_c), orig_end.eq(ld_c),
                            trail_len.eq(0), ui.eq(0), dl.eq(0), qhead.eq(0),
                            qlast.eq(nvars), search.eq(nvars),
                            search_stamp.eq(nvars), stamp_ctr.eq(nvars),
                            rs_cnt.eq(0), lu_u.eq(1), lu_v.eq(1),
                            rd_cnt.eq(0), rd_lim.eq(self.reduce_first), nlearned.eq(0),
                            lbd_stamp.eq(0), n_confl.eq(0),
                        ]

            with m.Case(S.LD_HDR):
                m.d.comb += [aw.addr.eq(ld_c), aw.data.eq(ld_len), aw.en.eq(1)]
                m.d.sync += [
                    lk_c.eq(ld_c), lk_l0.eq(ld_l0), lk_l1.eq(ld_l1),
                    lk_ret.eq(S.LD_END), st.eq(S.LK0),
                ]
            with m.Case(S.LD_END):
                m.d.sync += [ld_c.eq(ld_c + 3 + ld_len), ld_len.eq(0), st.eq(S.IDLE)]

            # ---------- link subroutine: add clause lk_c to watch lists ----------
            with m.Case(S.LK0):
                m.d.comb += hr.addr.eq(lk_l0)
                m.d.sync += st.eq(S.LK1)
            with m.Case(S.LK1):
                m.d.comb += [
                    aw.addr.eq(lk_c + 1), aw.data.eq(hr.data), aw.en.eq(1),
                    hw.addr.eq(lk_l0), hw.data.eq(Cat(Const(0, 1), lk_c)), hw.en.eq(1),
                ]
                m.d.sync += st.eq(S.LK2)
            with m.Case(S.LK2):
                m.d.comb += hr.addr.eq(lk_l1)
                m.d.sync += st.eq(S.LK3)
            with m.Case(S.LK3):
                m.d.comb += [
                    aw.addr.eq(lk_c + 2), aw.data.eq(hr.data), aw.en.eq(1),
                    hw.addr.eq(lk_l1), hw.data.eq(Cat(Const(1, 1), lk_c)), hw.en.eq(1),
                ]
                m.d.sync += st.eq(lk_ret)

            # ---------- start: init VMTF queue ----------
            with m.Case(S.INITQ):
                with m.If(iq > nvars):
                    m.d.sync += st.eq(S.U_RD)
                with m.Else():
                    m.d.comb += [
                        qpw.addr.eq(iq), qpw.data.eq(iq - 1), qpw.en.eq(1),
                        qnw.addr.eq(iq), qnw.data.eq(Mux(iq == nvars, 0, iq + 1)), qnw.en.eq(1),
                        stw.addr.eq(iq), stw.data.eq(iq), stw.en.eq(1),
                    ]
                    m.d.sync += iq.eq(iq + 1)

            # ---------- assert unit clauses ----------
            with m.Case(S.U_RD):
                with m.If(ui == nunits):
                    m.d.sync += [st.eq(S.P_NEXT), qhead.eq(0)]
                with m.Else():
                    m.d.comb += tr.addr.eq(ui)
                    m.d.sync += st.eq(S.U_VAL)
            with m.Case(S.U_VAL):
                m.d.comb += vr.addr.eq(var(tr.data))
                m.d.sync += [tv.eq(tr.data), st.eq(S.U_CHK)]
            with m.Case(S.U_CHK):
                m.d.sync += ui.eq(ui + 1)
                with m.If(lit_false(tv, vr.data)):
                    m.d.sync += st.eq(S.UNSAT)
                with m.Else():
                    with m.If(~vr.data[1]):
                        enqueue(tv, 0, 0)
                    m.d.sync += st.eq(S.U_RD)

            # ---------- propagation ----------
            with m.Case(S.P_NEXT):
                with m.If(qhead == trail_len):
                    m.d.sync += st.eq(S.D_0)
                with m.Else():
                    m.d.comb += tr.addr.eq(qhead)
                    m.d.sync += [st.eq(S.P_HEAD), qhead.eq(qhead + 1)]
            with m.Case(S.P_HEAD):
                m.d.comb += hr.addr.eq(tr.data ^ 1)
                m.d.sync += [fl.eq(tr.data ^ 1), prev_head.eq(1), st.eq(S.P_HEAD2)]
            with m.Case(S.P_HEAD2):
                m.d.sync += [cur.eq(hr.data), st.eq(S.W_START)]
            with m.Case(S.W_START):
                with m.If(cur == 0):
                    m.d.sync += st.eq(S.P_NEXT)
                with m.Elif(int(getattr(self, "dbg_chk", 0))):
                    m.d.comb += ar.addr.eq(cc + 3 + cs)
                    m.d.sync += st.eq(S.WD0)
                with m.Else():
                    m.d.comb += ar.addr.eq(cc + 1 + cs)
                    m.d.sync += st.eq(S.W1)
            with m.Case(S.WD0):
                with m.If(ar.data != fl):
                    m.d.sync += [st.eq(S.GIVEUP), info.eq(500)]
                with m.Else():
                    m.d.comb += ar.addr.eq(cc + 1 + cs)
                    m.d.sync += st.eq(S.W1)
            with m.Case(S.W1):
                m.d.comb += ar.addr.eq(cc + 4 - cs)
                m.d.sync += [nxt.eq(ar.data), st.eq(S.W2)]
            with m.Case(S.W2):
                m.d.comb += [ar.addr.eq(cc), vr.addr.eq(var(ar.data))]
                m.d.sync += [other.eq(ar.data), st.eq(S.W3)]
            with m.Case(S.W3):
                m.d.sync += [other_v.eq(vr.data), clen.eq(ar.data[:LENB])]
                with m.If(lit_true(other, vr.data)):
                    m.d.sync += [
                        prev_head.eq(0), prev_addr.eq(cc + 1 + cs),
                        cur.eq(nxt), st.eq(S.W_START),
                    ]
                with m.Elif(ar.data[:LENB] <= 2):
                    m.d.sync += st.eq(S.W_NOREP)
                with m.Else():
                    m.d.sync += [ki.eq(2), b_v.eq(0), c_v.eq(0), st.eq(S.SCAN)]
            with m.Case(S.SCAN):
                # stage A: issue arena read of literal ki
                a_v = Signal()
                m.d.comb += [a_v.eq(ki < clen), ar.addr.eq(cc + 3 + ki)]
                m.d.sync += [b_v.eq(a_v), b_k.eq(ki)]
                with m.If(a_v):
                    m.d.sync += ki.eq(ki + 1)
                # stage B: literal arrives, read its value
                m.d.comb += vr.addr.eq(var(ar.data))
                m.d.sync += [c_v.eq(b_v), c_k.eq(b_k), c_lit.eq(ar.data)]
                # stage C: check
                with m.If(c_v & ~lit_false(c_lit, vr.data)):
                    m.d.sync += [fq.eq(c_lit), fk.eq(c_k), st.eq(S.W_FOUND)]
                with m.Elif(~a_v & ~b_v & ~c_v):
                    m.d.sync += st.eq(S.W_NOREP)
            with m.Case(S.W_FOUND):
                # new watch literal into slot cs; read head of its list
                m.d.comb += [
                    aw.addr.eq(cc + 3 + cs), aw.data.eq(fq), aw.en.eq(1),
                    hr.addr.eq(fq), ar.addr.eq(cc + 3 + fk),
                ]
                m.d.sync += st.eq(S.W_F2)
            with m.Case(S.W_F2):
                m.d.comb += [aw.addr.eq(cc + 3 + fk), aw.data.eq(fl), aw.en.eq(1)]
                if getattr(self, "dbg_w", 0):
                    with m.If(ar.data != fq):
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(Cat(fk[:8], Const(0xF2, 8), n_confl[:16]))]
                m.d.sync += [hq.eq(hr.data), st.eq(S.W_F3)]
            with m.Case(S.W_F3):
                m.d.comb += [
                    aw.addr.eq(cc + 1 + cs), aw.data.eq(hq), aw.en.eq(1),
                    hw.addr.eq(fq), hw.data.eq(cur), hw.en.eq(1),
                ]
                m.d.sync += st.eq(S.W_F4)
            with m.Case(S.W_F4):
                # unlink from fl's list
                with m.If(prev_head):
                    m.d.comb += [hw.addr.eq(fl), hw.data.eq(nxt), hw.en.eq(1)]
                with m.Else():
                    m.d.comb += [aw.addr.eq(prev_addr), aw.data.eq(nxt), aw.en.eq(1)]
                m.d.sync += [cur.eq(nxt), st.eq(S.W_START)]
            with m.Case(S.W_NOREP):
                with m.If(~other_v[1]):
                    enqueue(other, dl, cc)
                    m.d.sync += [
                        prev_head.eq(0), prev_addr.eq(cc + 1 + cs),
                        cur.eq(nxt), st.eq(S.W_START),
                    ]
                with m.Else():
                    # other is false (true was handled in W3): conflict
                    m.d.sync += [confl.eq(cc), st.eq(S.A_INIT)]

            # ---------- conflict analysis ----------
            with m.Case(S.A_INIT):
                with m.If(dl == 0):
                    m.d.sync += st.eq(S.UNSAT)
                with m.Elif(~room_ok):
                    m.d.sync += [st.eq(S.GIVEUP), info.eq(INFO_NOROOM)]
                with m.Else():
                    m.d.comb += [lmw.addr.eq(dl), lmw.data.eq(lbd_stamp + 1), lmw.en.eq(1)]
                    m.d.sync += [
                        lbd_stamp.eq(lbd_stamp + 1), lbd.eq(1),
                        counter.eq(0), lidx.eq(1), btl.eq(0), bt_pos.eq(0),
                        ti.eq(trail_len - 1), pvar.eq(0), cl.eq(confl),
                        nbump.eq(0), st.eq(S.A_CL),
                    ]
            with m.Case(S.A_CL):
                m.d.comb += ar.addr.eq(cl)
                m.d.sync += st.eq(S.A_CL2)
            with m.Case(S.A_CL2):
                m.d.sync += [al_len.eq(ar.data[:LENB]), ak.eq(0), st.eq(S.A_LIT)]
            with m.Case(S.A_LIT):
                with m.If(ak == al_len):
                    m.d.sync += st.eq(S.A_TRAIL)
                with m.Else():
                    m.d.comb += ar.addr.eq(cl + 3 + ak)
                    m.d.sync += st.eq(S.A_LIT2)
            with m.Case(S.A_LIT2):
                m.d.sync += aq.eq(ar.data)
                with m.If(var(ar.data) == pvar):
                    m.d.sync += [ak.eq(ak + 1), st.eq(S.A_LIT)]
                with m.Else():
                    m.d.comb += [snr.addr.eq(var(ar.data)), lvr.addr.eq(var(ar.data))]
                    m.d.sync += st.eq(S.A_LIT3)
            with m.Case(S.A_LIT3):
                m.d.sync += alvl.eq(lvr.data)
                with m.If(~snr.data & (lvr.data != 0)):
                    m.d.comb += [
                        snw.addr.eq(var(aq)), snw.data.eq(1), snw.en.eq(1),
                        bbw.addr.eq(nbump), bbw.data.eq(var(aq)), bbw.en.eq(1),
                    ]
                    m.d.sync += nbump.eq(nbump + 1)
                    with m.If(lvr.data == dl):
                        m.d.sync += [counter.eq(counter + 1), ak.eq(ak + 1), st.eq(S.A_LIT)]
                    with m.Else():
                        m.d.comb += [
                            aw.addr.eq(free + 3 + lidx), aw.data.eq(aq), aw.en.eq(1),
                            lmr.addr.eq(lvr.data),
                        ]
                        m.d.sync += [lidx.eq(lidx + 1), st.eq(S.A_LIT4)]
                        with m.If(lvr.data > btl):
                            m.d.sync += [btl.eq(lvr.data), bt_pos.eq(lidx), bt_lit.eq(aq)]
                with m.Else():
                    m.d.sync += [ak.eq(ak + 1), st.eq(S.A_LIT)]
            with m.Case(S.A_LIT4):
                with m.If(lmr.data != lbd_stamp):
                    m.d.comb += [lmw.addr.eq(alvl), lmw.data.eq(lbd_stamp), lmw.en.eq(1)]
                    m.d.sync += lbd.eq(lbd + 1)
                m.d.sync += [ak.eq(ak + 1), st.eq(S.A_LIT)]
            with m.Case(S.A_TRAIL):
                m.d.comb += tr.addr.eq(ti)
                m.d.sync += st.eq(S.A_T2)
            with m.Case(S.A_T2):
                m.d.comb += snr.addr.eq(var(tr.data))
                m.d.sync += [tv.eq(tr.data), st.eq(S.A_T3)]
            with m.Case(S.A_T3):
                m.d.sync += ti.eq(ti - 1)
                with m.If(snr.data):
                    m.d.comb += [snw.addr.eq(var(tv)), snw.data.eq(0), snw.en.eq(1)]
                    m.d.sync += counter.eq(counter - 1)
                    with m.If(counter == 1):
                        m.d.comb += [aw.addr.eq(free + 3), aw.data.eq(tv ^ 1), aw.en.eq(1)]
                        m.d.sync += [uip.eq(tv ^ 1), ak.eq(1), b_v.eq(0), st.eq(S.A_CLR)]
                    with m.Else():
                        m.d.comb += rsr.addr.eq(var(tv))
                        m.d.sync += [pvar.eq(var(tv)), st.eq(S.A_T4)]
                with m.Else():
                    m.d.sync += st.eq(S.A_TRAIL)
            with m.Case(S.A_T4):
                m.d.sync += [cl.eq(rsr.data), st.eq(S.A_CL)]
            with m.Case(S.A_CLR):
                # clear seen of lower-level learned literals; capture lit index 1
                av = Signal()
                m.d.comb += [av.eq(ak < lidx), ar.addr.eq(free + 3 + ak)]
                m.d.sync += [b_v.eq(av), b_k.eq(ak)]
                with m.If(av):
                    m.d.sync += ak.eq(ak + 1)
                with m.If(b_v):
                    m.d.comb += [snw.addr.eq(var(ar.data)), snw.data.eq(0), snw.en.eq(1)]
                    with m.If(b_k == 1):
                        m.d.sync += lit1.eq(ar.data)
                with m.If(~av & ~b_v):
                    m.d.sync += st.eq(S.A_SW)
            with m.Case(S.A_SW):
                with m.If((lidx >= 2) & (bt_pos != 1)):
                    m.d.comb += [aw.addr.eq(free + 3 + bt_pos), aw.data.eq(lit1), aw.en.eq(1)]
                m.d.sync += st.eq(S.A_SW2)
            with m.Case(S.A_SW2):
                with m.If(lidx >= 2):
                    m.d.comb += [aw.addr.eq(free + 4), aw.data.eq(bt_lit), aw.en.eq(1)]
                m.d.sync += [bi.eq(0), st.eq(S.B_RD)]

            # ---------- VMTF bump: move analyzed vars to the end of the queue ----------
            with m.Case(S.B_RD):
                with m.If(bi == nbump):
                    m.d.sync += [bt_ret.eq(S.L_0), st.eq(S.BT0)]
                with m.Else():
                    m.d.comb += bbr.addr.eq(bi)
                    m.d.sync += [bi.eq(bi + 1), st.eq(S.B_1)]
            with m.Case(S.B_1):
                m.d.comb += [qpr.addr.eq(bbr.data), qnr.addr.eq(bbr.data)]
                m.d.sync += bu.eq(bbr.data)
                with m.If(bbr.data == qlast):
                    m.d.comb += [stw.addr.eq(bbr.data), stw.data.eq(stamp_ctr + 1), stw.en.eq(1)]
                    m.d.sync += [stamp_ctr.eq(stamp_ctr + 1), st.eq(S.B_RD)]
                with m.Else():
                    m.d.sync += st.eq(S.B_2)
            with m.Case(S.B_2):
                m.d.sync += [bpu.eq(qpr.data), bnu.eq(qnr.data), st.eq(S.B_3)]
                with m.If(qpr.data != 0):
                    m.d.comb += [qnw.addr.eq(qpr.data), qnw.data.eq(qnr.data), qnw.en.eq(1)]
                m.d.comb += [qpw.addr.eq(qnr.data), qpw.data.eq(qpr.data), qpw.en.eq(1)]
            with m.Case(S.B_3):
                m.d.comb += [
                    qnw.addr.eq(qlast), qnw.data.eq(bu), qnw.en.eq(1),
                    qpw.addr.eq(bu), qpw.data.eq(qlast), qpw.en.eq(1),
                    stw.addr.eq(bu), stw.data.eq(stamp_ctr + 1), stw.en.eq(1),
                ]
                m.d.sync += [stamp_ctr.eq(stamp_ctr + 1), qlast.eq(bu), st.eq(S.B_4)]
            with m.Case(S.B_4):
                m.d.comb += [qnw.addr.eq(bu), qnw.data.eq(0), qnw.en.eq(1)]
                m.d.sync += st.eq(S.B_RD)

            # ---------- backtrack to level btl, then go to bt_ret ----------
            with m.Case(S.BT0):
                with m.If(dl == btl):
                    m.d.sync += st.eq(bt_ret)
                with m.Else():
                    m.d.comb += tlr.addr.eq(btl + 1)
                    m.d.sync += st.eq(S.BT1)
            with m.Case(S.BT1):
                m.d.sync += [
                    tpos.eq(tlr.data), bn.eq(trail_len - tlr.data),
                    bti.eq(trail_len - 1), bb_v.eq(0), bc_v.eq(0), st.eq(S.BT_LOOP),
                ]
            with m.Case(S.BT_LOOP):
                bav = Signal()
                m.d.comb += [bav.eq(bn != 0), tr.addr.eq(bti)]
                m.d.sync += bb_v.eq(bav)
                with m.If(bav):
                    m.d.sync += [bti.eq(bti - 1), bn.eq(bn - 1)]
                # stage B: unassign
                with m.If(bb_v):
                    m.d.comb += [
                        vw.addr.eq(var(tr.data)), vw.data.eq(0), vw.en.eq(1),
                        phw.addr.eq(var(tr.data)), phw.data.eq(~tr.data[0]), phw.en.eq(1),
                    ]
                m.d.comb += str_.addr.eq(var(tr.data))
                m.d.sync += [bc_v.eq(bb_v), bc_var.eq(var(tr.data))]
                # stage C: VMTF search pointer update
                with m.If(bc_v & (str_.data > search_stamp)):
                    m.d.sync += [search.eq(bc_var), search_stamp.eq(str_.data)]
                with m.If(~bav & ~bb_v & ~bc_v):
                    m.d.sync += [
                        trail_len.eq(tpos), qhead.eq(tpos), dl.eq(btl), st.eq(bt_ret),
                    ]

            # ---------- learn: store clause, assert UIP ----------
            with m.Case(S.L_0):
                with m.If(lidx == 1):
                    enqueue(uip, 0, 0)
                    m.d.sync += st.eq(S.POST)
                with m.Else():
                    m.d.comb += [
                        aw.addr.eq(free),
                        aw.data.eq(Cat(lidx[:LENB], Mux(lbd > 15, 15, lbd[:4]), Const(1, 1))),
                        aw.en.eq(1),
                    ]
                    m.d.sync += [
                        lk_c.eq(free), lk_l0.eq(uip), lk_l1.eq(bt_lit),
                        lk_ret.eq(S.L_1), st.eq(S.LK0),
                    ]
            with m.Case(S.L_1):
                enqueue(uip, dl, free)
                m.d.sync += [
                    free.eq(free + 3 + lidx), nlearned.eq(nlearned + 1), st.eq(S.POST),
                ]
            with m.Case(S.POST):
                m.d.sync += [
                    n_confl.eq(n_confl + 1), rs_cnt.eq(rs_cnt + 1), rd_cnt.eq(rd_cnt + 1),
                ]
                with m.If(must_reduce | (rs_cnt + 1 >= rs_lim)):
                    m.d.sync += [btl.eq(0), bt_ret.eq(S.RS_1), st.eq(S.BT0), rs_cnt.eq(0)]
                    # Luby (reluctant doubling)
                    with m.If((lu_u & -lu_u) == lu_v):
                        m.d.sync += [lu_u.eq(lu_u + 1), lu_v.eq(1)]
                    with m.Else():
                        m.d.sync += lu_v.eq(lu_v << 1)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)
            with m.Case(S.RS_1):
                with m.If(must_reduce & int(getattr(self, "dbg_nored", 0))):
                    m.d.sync += [st.eq(S.GIVEUP), info.eq(77)]
                with m.Elif(must_reduce):
                    m.d.sync += [ra.eq(orig_end), st.eq(S.R_HIST)]
                    for i in range(16):
                        m.d.sync += hist[i].eq(0)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)

            # ---------- reduce learned clause DB (at level 0) ----------
            with m.Case(S.R_HIST):
                with m.If(ra >= free):
                    m.d.sync += [rt_j.eq(0), cum.eq(0), thr.eq(15), quota.eq(0),
                                 thr_found.eq(0), st.eq(S.R_THR)]
                with m.Else():
                    m.d.comb += ar.addr.eq(ra)
                    m.d.sync += st.eq(S.R_HIST2)
            with m.Case(S.R_HIST2):
                lb = ar.data[LENB:LENB + 4]
                m.d.sync += [hist[lb].eq(hist[lb] + 1), ra.eq(ra + 3 + ar.data[:LENB]),
                             st.eq(S.R_HIST)]
            with m.Case(S.R_THR):
                keep = nlearned >> 1
                with m.If(rt_j == 16):
                    m.d.sync += [hi.eq(0), st.eq(S.R_HEADS)]
                with m.Else():
                    ncum = cum + hist[rt_j[:4]]
                    m.d.sync += [cum.eq(ncum), rt_j.eq(rt_j + 1)]
                    with m.If(~thr_found & (ncum >= keep)):
                        m.d.sync += [thr.eq(rt_j[:4]), quota.eq(ncum - keep), thr_found.eq(1)]
            with m.Case(S.R_HEADS):
                m.d.comb += [hw.addr.eq(hi), hw.data.eq(0), hw.en.eq(1)]
                m.d.sync += hi.eq(hi + 1)
                with m.If(hi == 2 * nvars + 1):
                    m.d.sync += [src.eq(self.astart), dst.eq(self.astart), eqdel.eq(0), kept.eq(0),
                                 st.eq(S.R_WALK)]
            with m.Case(S.R_WALK):
                with m.If(src >= free):
                    m.d.sync += st.eq(S.R_END)
                with m.Else():
                    m.d.comb += ar.addr.eq(src)
                    m.d.sync += st.eq(S.R_W2)
            with m.Case(S.R_W2):
                h = ar.data
                hl = h[:LENB]
                hlbd = h[LENB:LENB + 4]
                hlearn = h[17]
                m.d.sync += [rlen.eq(hl), rhdr.eq(h)]
                is_eq = hlearn & (hlbd == thr)
                dele = hlearn & ((hlbd > thr) | (is_eq & (eqdel < quota)))
                with m.If(is_eq & (eqdel < quota)):
                    m.d.sync += eqdel.eq(eqdel + 1)
                with m.If(dele):
                    m.d.sync += [src.eq(src + 3 + hl), st.eq(S.R_WALK)]
                with m.Else():
                    with m.If(hlearn):
                        m.d.comb += [aw.addr.eq(dst), aw.data.eq(h), aw.en.eq(1)]
                        m.d.sync += kept.eq(kept + 1)
                    m.d.sync += [cp_n.eq(Mux(src == dst, 2, hl)), cj.eq(0), cb_v.eq(0),
                                 st.eq(S.R_COPY)]
            with m.Case(S.R_COPY):
                cav = Signal()
                m.d.comb += [cav.eq(cj < cp_n), ar.addr.eq(src + 3 + cj)]
                m.d.sync += [cb_v.eq(cav), cb_j.eq(cj)]
                with m.If(cav):
                    m.d.sync += cj.eq(cj + 1)
                with m.If(cb_v):
                    m.d.comb += [aw.addr.eq(dst + 3 + cb_j), aw.data.eq(ar.data), aw.en.eq(1)]
                    with m.If(cb_j == 0):
                        m.d.sync += lk_l0.eq(ar.data)
                    with m.If(cb_j == 1):
                        m.d.sync += lk_l1.eq(ar.data)
                with m.If(~cav & ~cb_v):
                    m.d.sync += [lk_c.eq(dst), lk_ret.eq(S.R_LNK), st.eq(S.LK0)]
            with m.Case(S.R_LNK):
                m.d.sync += [src.eq(src + 3 + rlen), dst.eq(dst + 3 + rlen), st.eq(S.R_WALK)]
            with m.Case(S.R_END):
                m.d.sync += [free.eq(dst), nlearned.eq(kept), rd_cnt.eq(0),
                             rd_lim.eq(rd_lim + self.reduce_inc)]
                with m.If((dst + nvars + 8) >= self.arena_limit):
                    with m.If(kept == 0):
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(INFO_NOROOM)]
                    with m.Else():
                        m.d.sync += [ra.eq(orig_end), st.eq(S.R_HIST)]
                        for i in range(16):
                            m.d.sync += hist[i].eq(0)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)

            # ---------- decide (VMTF) ----------
            with m.Case(S.D_0):
                with m.If(int(getattr(self, "dbg_inv", 0)) & ((n_confl[:8] == 0) | (search == 0)) & (last_chk != n_confl)):
                    m.d.sync += [last_chk.eq(n_confl), iv_a.eq(self.astart), st.eq(S.IV0)]
                with m.Elif(search == 0):
                    m.d.sync += [st.eq(S.DBG0), iq.eq(1)]
                with m.Else():
                    m.d.comb += [vr.addr.eq(search), qpr.addr.eq(search),
                                 str_.addr.eq(search), phr.addr.eq(search)]
                    m.d.sync += st.eq(S.D_1)
            with m.Case(S.D_1):
                with m.If(vr.data[1]):
                    m.d.sync += [search.eq(qpr.data), st.eq(S.D_0)]
                with m.Else():
                    dlit_ = Cat(~phr.data[0], search)
                    m.d.comb += [tlw.addr.eq(dl + 1), tlw.data.eq(trail_len), tlw.en.eq(1)]
                    enqueue(dlit_, dl + 1, 0)
                    m.d.sync += [search_stamp.eq(str_.data), dl.eq(dl + 1), st.eq(S.P_NEXT)]

            with m.Case(S.IV0):
                with m.If(iv_a >= free):
                    m.d.sync += st.eq(S.D_0)
                with m.Else():
                    m.d.comb += ar.addr.eq(iv_a)
                    m.d.sync += st.eq(S.IV1)
            with m.Case(S.IV1):
                m.d.comb += ar.addr.eq(iv_a + 3)
                m.d.sync += [iv_len.eq(ar.data[:LENB]), st.eq(S.IV2)]
            with m.Case(S.IV2):
                m.d.comb += ar.addr.eq(iv_a + 4)
                m.d.sync += [iv_l0.eq(ar.data), st.eq(S.IV3)]
            with m.Case(S.IV3):
                m.d.comb += vr.addr.eq(var(iv_l0))
                m.d.sync += [iv_l1.eq(ar.data), st.eq(S.IV4)]
            with m.Case(S.IV4):
                m.d.comb += vr.addr.eq(var(iv_l1))
                m.d.sync += [iv_v0.eq(vr.data), st.eq(S.IV5)]
            with m.Case(S.IV5):
                bad = ((lit_false(iv_l0, iv_v0) & ~lit_true(iv_l1, vr.data))
                       | (lit_false(iv_l1, vr.data) & ~lit_true(iv_l0, iv_v0)))
                with m.If(bad):
                    m.d.sync += [st.eq(S.GIVEUP), info.eq(Cat(iv_a[:16], n_confl[:15], Const(1, 1)))]
                with m.Else():
                    m.d.sync += [iv_a.eq(iv_a + 3 + iv_len), st.eq(S.IV0)]
            with m.Case(S.FC0):
                with m.If(iv_a >= orig_end):
                    m.d.sync += st.eq(S.SAT)
                with m.Else():
                    m.d.comb += ar.addr.eq(iv_a)
                    m.d.sync += [st.eq(S.FC1), ki.eq(0), iv_v0.eq(0), fc_cnt.eq(fc_cnt + 1)]
            with m.Case(S.FC1):
                m.d.sync += [iv_len.eq(ar.data[:LENB]), st.eq(S.FC2)]
                if getattr(self, "dbg_len3", 0):
                    with m.If(ar.data != 3):
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(Cat(iv_a, ar.data[:15]))]
            with m.Case(S.FC2):
                with m.If(ki == iv_len):
                    with m.If(iv_v0[0]):
                        m.d.sync += [iv_a.eq(iv_a + 3 + iv_len), st.eq(S.FC0)]
                    with m.Else():
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(3)]
                with m.Else():
                    m.d.comb += ar.addr.eq(iv_a + 3 + ki)
                    if getattr(self, "dbg_sh", 0):
                        m.d.comb += shr.addr.eq(iv_a + 3 + ki)
                    m.d.sync += [st.eq(S.FC3)]
            with m.Case(S.FC3):
                if getattr(self, "dbg_sh", 0):
                    m.d.comb += vr.addr.eq(var(shr.data))
                    m.d.sync += [iv_l0.eq(shr.data), st.eq(S.FC4)]
                else:
                    m.d.comb += vr.addr.eq(var(ar.data))
                    m.d.sync += [iv_l0.eq(ar.data), st.eq(S.FC4)]
            with m.Case(S.FC4):
                with m.If(lit_true(iv_l0, vr.data)):
                    m.d.sync += iv_v0.eq(1)
                m.d.sync += [ki.eq(ki + 1), st.eq(S.FC2)]
            with m.Case(S.DBG0):
                m.d.comb += vr.addr.eq(iq)
                m.d.sync += st.eq(S.DBG1)
            with m.Case(S.DBG1):
                with m.If(~vr.data[1]):
                    m.d.sync += [st.eq(S.GIVEUP), info.eq(4)]
                with m.Elif(iq >= nvars):
                    m.d.sync += [st.eq(S.FC0), iv_a.eq(self.astart)]
                with m.Else():
                    m.d.sync += [iq.eq(iq + 1), st.eq(S.DBG0)]
            # ---------- results ----------
            with m.Case(S.SAT):
                m.d.comb += self.done.eq(1)
                m.d.sync += [result.eq(1), st.eq(S.HALT)]
                m.d.comb += self.result.eq(1)
            with m.Case(S.UNSAT):
                m.d.comb += [self.done.eq(1), self.result.eq(2)]
                m.d.sync += [result.eq(2), st.eq(S.HALT)]
            with m.Case(S.GIVEUP):
                m.d.comb += [self.done.eq(1), self.result.eq(0)]
                m.d.sync += [result.eq(0), st.eq(S.HALT)]
            with m.Case(S.REJECT):
                m.d.comb += self.rejected.eq(1)
                m.d.sync += st.eq(S.HALT)
            with m.Case(S.HALT):
                m.d.comb += vr.addr.eq(self.model_addr[:VB] + 1)

        if getattr(self, "dbg_w", 0):
            okst = [S.W_FOUND, S.W_F2, S.W_F3, S.W_F4, S.LK1, S.LK3, S.R_COPY, S.IDLE, S.LD_HDR]
            okw = Signal()
            m.d.comb += okw.eq(0)
            for o in okst:
                with m.If(st == o):
                    m.d.comb += okw.eq(1)
            with m.If(aw.en & (aw.addr >= self.astart) & (aw.addr < orig_end) & ~okw & (st != S.IDLE)):
                m.d.sync += [st.eq(S.GIVEUP), info.eq(Cat(st, Const(0, 1), Const(0xEE, 8), n_confl[:16]))]
        if getattr(self, "dbg_a4", 0):
            with m.If(aw.en & (aw.addr == self.astart) & (st != S.IDLE) & (st != S.LD_HDR)):
                m.d.sync += [st.eq(S.GIVEUP), info.eq(Cat(st, Const(0, 1), aw.data[:16], n_confl[:8]))]
        # abort has priority over everything
        with m.If(self.abort & (st != S.CLEAR) & ((st != S.IDLE) | dirty)):
            m.d.sync += [st.eq(S.CLEAR), clr.eq(0), dirty.eq(0), start_pend.eq(0)]

        return m
