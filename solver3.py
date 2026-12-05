"""Team Turing CDCL SAT solver, v3 datapath (Amaranth).

Clause arena: 72-bit words (2 BRAMs of 512x36 side by side per 512 words).
Clause at word c, header word W0:
    [0:16]  next0   watch-list pointer for slot 0 (pointer = c<<1 | slot, 0 = null)
    [16:32] next1
    [32:45] lit0    (watched)
    [45:58] lit1    (watched)
    [58]    short   1: a 3-literal original clause stored in one word
    short=1: [59:72] lit2
    short=0: [59:68] len (2..511), [68] learned, [69:72] lbd (capped at 7)
Long clauses (short=0) keep literals 2.. in words c+1.., 5 literals per word
([0:13], [13:26], [26:39], [39:52], [52:65]).  Words = 1 + (len+2)//5.

Watch visit: one arena read gives the next pointer and both watches, so a
visit whose other watch is true costs 1 cycle in steady state (VE->VE), and a
short clause never needs a replacement scan.  Long clauses scan 5 literals
per cycle (val memory has 5 read ports).

Algorithm otherwise as v1/v2: 1UIP, LBD, VMTF, phase saving, Luby restarts,
LBD-halving reduce with compaction, SAT self-check, abort -> CLEAR.
"""

from amaranth import Array, Cat, Const, Elaboratable, Module, Mux, Signal, signed, unsigned
from amaranth.lib.memory import Memory

VB = 12
MAXV = (1 << VB) - 1
NV = 1 << VB
LB = VB + 1
AB = 15                 # arena word address bits (pointer = 16 bits)
PB = AB + 1
AW = 72
ARENA_WORDS = 16384
ASTART = 1
LENB = 9
MAXLEN = (1 << LENB) - 1
CB = 32
LUBY_UNIT_SHIFT = 7
REDUCE_FIRST = 2000
REDUCE_INC = 300

INFO_OVERFLOW = 1
INFO_NOROOM = 2
INFO_SELFCHECK = 3
INFO_UNASSIGNED = 4

_STATES = """
CLEAR IDLE LD_W LD_HDR LD_END LK0 LK1 LK2 LK3 LK4
INITQ U_RD U_VAL U_CHK
P_NEXT P_HEAD P_HEAD2 V0 VD VE SCAN M0 MH M1 M2 NOREP
A_INIT A_CL A_CL1 A_FEED A_TRAIL A_RS A_DONE A_WR A_WR2
B_RD B_1 B_2 B_3
BT0 BT1 BT_LOOP
L_0 L_1 POST RS_1
R_HIST R_HIST2 R_HIST3 R_THR R_HEADS R_WALK R_W2 R_W3 R_COPY R_LNK R_END
D_0 D_1
K_0 K_1 F_0 F_1 F_2 F_3 F_4
SAT UNSAT GIVEUP REJECT HALT
""".split()
S = type("S", (), {name: i for i, name in enumerate(_STATES)})
SB = 7


class Solver(Elaboratable):
    max_vars = MAXV
    max_clauses = 60000
    max_lits = 60000
    reduce_first = REDUCE_FIRST
    reduce_inc = REDUCE_INC
    arena_words = ARENA_WORDS
    astart = ASTART

    def __init__(self):
        self.start = Signal()
        self.abort = Signal()
        self.nvars = Signal(32)
        self.nclauses = Signal(32)
        self.nlits = Signal(32)
        self.load_valid = Signal()
        self.load_data = Signal(signed(32))
        self.model_addr = Signal(32)
        self.idle = Signal()
        self.load_ready = Signal()
        self.done = Signal()
        self.rejected = Signal()
        self.result = Signal(2)
        self.info = Signal(32)
        self.model_val = Signal()

    def elaborate(self, platform):
        m = Module()
        LIMIT = self.arena_words

        def mem(name, width, depth, nread=1):
            mm = Memory(shape=unsigned(width), depth=depth, init=[], attrs={"no_rw_check": 1})
            m.submodules[name] = mm
            rps = [mm.read_port() for _ in range(nread)]
            return rps + [mm.write_port()]

        class _P:
            pass

        def split_mem(name, width, depth):
            # one 1-bit memory per bit: each maps to a BRAM in 16Kx1 mode, so
            # there is no output multiplexer (critical for pointer chasing).
            rp, wp = _P(), _P()
            rp.addr = Signal(range(depth), name=f"{name}_raddr")
            rp.data = Signal(width, name=f"{name}_rdata")
            wp.addr = Signal(range(depth), name=f"{name}_waddr")
            wp.data = Signal(width, name=f"{name}_wdata")
            wp.en = Signal(name=f"{name}_wen")
            for b in range(width):
                mm = Memory(shape=1, depth=depth, init=[], attrs={"no_rw_check": 1})
                m.submodules[f"{name}{b}"] = mm
                r = mm.read_port()
                w = mm.write_port()
                m.d.comb += [r.addr.eq(rp.addr), rp.data[b].eq(r.data),
                             w.addr.eq(wp.addr), w.data.eq(wp.data[b]), w.en.eq(wp.en)]
            return rp, wp

        ar, aw = split_mem("arena", AW, LIMIT)
        hr, hw = mem("head", PB, 2 * NV)
        vrs = mem("val", 2, NV, nread=5)
        vw = vrs.pop()
        vr = vrs[0]
        phr, phw = mem("phase", 1, NV)
        lvr, lvw = mem("level", VB, NV)
        rsr, rsw = mem("reason", AB, NV)
        tr, tw = mem("trail", LB, NV)
        tlr, tlw = mem("trail_lim", VB + 1, NV)
        snr, snw = mem("seen", 1, NV)
        lmr, lmw = mem("lvlmark", 16, NV)
        bbr, bbw = mem("bumpbuf", VB, NV)
        lbr, lbw = mem("learnbuf", LB, NV)
        qpr, qpw = mem("qprev", VB, NV)
        qnr, qnw = mem("qnext", VB, NV)
        str_, stw = mem("stamp", CB, NV)

        st = Signal(SB, init=S.CLEAR)
        dirty = Signal()
        start_pend = Signal()
        nvars = Signal(VB)
        m.d.comb += nvars.eq(self.nvars[:VB])
        if hasattr(self, "dbg_st"):
            m.d.comb += self.dbg_st.eq(st)

        def var(l):
            return l[1:LB]

        def lit_true(l, v):
            return v[1] & (v[0] ^ l[0])

        def lit_false(l, v):
            return v[1] & ~(v[0] ^ l[0])

        def w_next(w, s):
            return Mux(s, w[16:32], w[0:16])

        def w_setnext(w, s, p):
            return Mux(s, Cat(w[0:16], p, w[32:72]), Cat(p, w[16:72]))

        def w_lit(w, s):
            return Mux(s, w[45:58], w[32:45])

        div5tab = Array(Const((i + 2) // 5, LENB) for i in range(1 << LENB))

        def lw(n):
            # number of literal words of a long clause of length n: (n+2)//5 via a ROM
            return div5tab[n[:LENB]]

        def nwords(short, n):
            return Mux(short, 1, 1 + lw(n))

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

        ld_c = Signal(AB + 1, init=ASTART)
        ld_len = Signal(LENB + 2)
        ld_l0 = Signal(LB)
        ld_l1 = Signal(LB)
        pk = Array(Signal(LB, name=f"pk{i}") for i in range(5))
        pn = Signal(3)
        ld_wi = Signal(LENB)

        lk_c = Signal(AB)
        lk_rest = Signal(40)    # W0[32:72]
        lk_h0 = Signal(PB)
        lk_h1 = Signal(PB)
        wc_v = Signal()
        wc_k = Signal(VB + 1)
        wc_lit = Signal(LB)
        lk_ret = Signal(SB)

        fl = Signal(LB)
        cur = Signal(PB)
        nxt = Signal(PB)
        cc = Signal(AB)
        cs = Signal()
        m.d.comb += [cc.eq(cur[1:]), cs.eq(cur[0])]
        wcur = Signal(AW)
        other = Signal(LB)
        fw_v = Signal()
        fw_var = Signal(VB)
        fw_val = Signal(2)
        prev_head = Signal()
        prev_c = Signal(AB)
        prev_s = Signal()
        prev_w = Signal(AW)
        other_v = Signal(2)
        # scan
        kw = Signal(LENB)
        nlw = Signal(LENB)
        srem = Signal(LENB + 1)
        sb_v = Signal()
        sb_kw = Signal(LENB)
        sb_rem = Signal(LENB + 1)
        sc_v = Signal()
        sc_kw = Signal(LENB)
        sc_rem = Signal(LENB + 1)
        sc_w = Signal(65)
        fq = Signal(LB)
        fkw = Signal(LENB)
        fj = Signal(3)
        fword = Signal(65)
        fshort = Signal()
        hq = Signal(PB)

        # analysis
        confl = Signal(AB)
        cl = Signal(AB)
        pvar = Signal(VB)
        counter = Signal(VB + 1)
        lidx = Signal(VB + 1)
        btl = Signal(VB + 1)
        bt_pos = Signal(VB + 1)
        bt_lit = Signal(LB)
        uip = Signal(LB)
        lbd = Signal(VB + 1)
        lbd_stamp = Signal(16)
        nbump = Signal(VB + 1)
        fd_w = Signal(65)
        fd_k = Signal(3)
        fd_n = Signal(LENB + 1)
        fd_addr = Signal(AB)
        s3_v = Signal()
        s3_lit = Signal(LB)
        lm_v = Signal()
        lm_var = Signal(VB)
        s4_v = Signal()
        s4_lvl = Signal(VB)
        l4_v = Signal()
        l4_lvl = Signal(VB)
        ti = Signal(VB + 1)
        t1_v = Signal()
        t1_idx = Signal(VB + 1)
        t2_v = Signal()
        t2_idx = Signal(VB + 1)
        t2_lit = Signal(LB)
        wk = Signal(VB + 1)
        wb_v = Signal()
        wb_k = Signal(VB + 1)
        wptr = Signal(AB + 1)
        nolearn = Signal()
        bi = Signal(VB + 1)
        bu = Signal(VB)
        qlast = Signal(VB)
        search = Signal(VB)
        search_stamp = Signal(CB)
        stamp_ctr = Signal(CB)
        iq = Signal(VB + 1)
        bt_ret = Signal(SB)
        tpos = Signal(VB + 1)
        bn = Signal(VB + 1)
        bti = Signal(VB + 1)
        bb_v = Signal()
        bc_v = Signal()
        bc_var = Signal(VB)
        rs_cnt = Signal(CB)
        lu_u = Signal(CB)
        lu_v = Signal(CB)
        rd_cnt = Signal(CB)
        rd_lim = Signal(CB)
        nlearned = Signal(AB + 1)
        hist = Array(Signal(AB + 1, name=f"hist{i}") for i in range(8))
        rt_j = Signal(4)
        cum = Signal(AB + 2)
        thr = Signal(3)
        quota = Signal(AB + 2)
        thr_found = Signal()
        eqdel = Signal(AB + 2)
        kept = Signal(AB + 1)
        ra = Signal(AB + 1)
        src = Signal(AB + 1)
        dst = Signal(AB + 1)
        rnw = Signal(LENB)
        cp_n = Signal(LENB + 1)
        cj = Signal(LENB + 1)
        cb_v = Signal()
        cb_j = Signal(LENB + 1)
        cw_v = Signal()
        cw_j = Signal(LENB + 1)
        cw_d = Signal(AW)
        rw = Signal(AW)
        hi = Signal(VB + 2)
        n_confl = Signal(CB)
        clr = Signal(VB + 2)
        fc_a = Signal(AB + 1)
        fc_k = Signal(LENB + 1)
        fc_wi = Signal(LENB)
        fc_j = Signal(3)
        fc_w0 = Signal(AW)
        fc_len = Signal(LENB)
        fc_ok = Signal()
        fc_lit = Signal(LB)

        room_ok = Signal()
        m.d.comb += room_ok.eq((free + 4 + (nvars >> 2)) < LIMIT)
        rs_lim = Signal(CB + LUBY_UNIT_SHIFT)
        m.d.comb += rs_lim.eq(lu_v << LUBY_UNIT_SHIFT)
        must_reduce = Signal()
        m.d.comb += must_reduce.eq((rd_cnt >= rd_lim) | ~room_ok)

        result = Signal(2)
        info = Signal(32)
        m.d.comb += [
            self.idle.eq(((st == S.IDLE) | (st == S.CLEAR)) & ~dirty),
            self.load_ready.eq(st == S.IDLE),
            self.result.eq(result),
            self.info.eq(info),
            self.model_val.eq(vr.data[0]),
        ]

        for wp in (aw, hw, vw, phw, lvw, rsw, tw, tlw, snw, lmw, bbw, lbw, qpw, qnw, stw):
            m.d.comb += wp.en.eq(0)

        def enqueue_addr(l, level, reason):
            m.d.comb += [
                vw.addr.eq(var(l)), vw.data.eq(Cat(~l[0], 1)),
                lvw.addr.eq(var(l)), lvw.data.eq(level),
                rsw.addr.eq(var(l)), rsw.data.eq(reason),
                tw.addr.eq(trail_len), tw.data.eq(l),
            ]

        def enqueue_en():
            m.d.comb += [vw.en.eq(1), lvw.en.eq(1), rsw.en.eq(1), tw.en.eq(1)]
            m.d.sync += trail_len.eq(trail_len + 1)

        def enqueue(l, level, reason):
            enqueue_addr(l, level, reason)
            enqueue_en()

        def awrite(addr, data):
            m.d.comb += [aw.addr.eq(addr), aw.data.eq(data), aw.en.eq(1)]

        d = self.load_data
        dneg = d[31]
        dabs = Signal(32)
        m.d.comb += dabs.eq(Mux(dneg, -d, d))
        dlit = Signal(LB)
        m.d.comb += dlit.eq(Cat(dneg, dabs[:VB]))

        with m.If(self.start):
            m.d.sync += start_pend.eq(1)

        m.d.sync += fw_v.eq(0)

        # "VD" actions for the clause word `w` reached via pointer `p`:
        # read values of the other watch (and lit2 of a short clause),
        # speculatively read the next clause in the list.
        def visit_comb(w, p):
            s = p[0]
            m.d.comb += [vr.addr.eq(var(w_lit(w, ~s))), vrs[1].addr.eq(var(w[59:72]))]

        def visit_sync(w, p):
            s = p[0]
            m.d.sync += [cur.eq(p), wcur.eq(w), other.eq(w_lit(w, ~s)), nxt.eq(w_next(w, s)),
                         st.eq(S.VE)]

        def visit_data(w, p):
            visit_comb(w, p)
            visit_sync(w, p)

        with m.Switch(st):
            # ---------------- clear ----------------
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
                m.d.sync += [
                    free.eq(self.astart), orig_end.eq(self.astart), trail_len.eq(0),
                    qhead.eq(0), dl.eq(0), nunits.eq(0), empty.eq(0),
                    ovf.eq(0), ld_c.eq(self.astart), ld_len.eq(0), pn.eq(0), ld_wi.eq(0),
                    result.eq(0), info.eq(0), lbd_stamp.eq(0), n_confl.eq(0),
                ]

            # ---------------- idle / load ----------------
            with m.Case(S.IDLE):
                with m.If(self.load_valid):
                    m.d.sync += dirty.eq(1)
                    with m.If(d != 0):
                        with m.If((ld_len >= MAXLEN) | (dabs[:VB] == 0) | (dabs[VB:] != 0)
                                  | ((ld_c + 2 + ld_wi) >= LIMIT)):
                            m.d.sync += ovf.eq(1)
                        with m.Else():
                            m.d.sync += ld_len.eq(ld_len + 1)
                            with m.If(ld_len == 0):
                                m.d.sync += ld_l0.eq(dlit)
                            with m.Elif(ld_len == 1):
                                m.d.sync += ld_l1.eq(dlit)
                            with m.Elif(pn == 4):
                                awrite(ld_c + 1 + ld_wi, Cat(pk[0], pk[1], pk[2], pk[3], dlit))
                                m.d.sync += [pn.eq(0), ld_wi.eq(ld_wi + 1)]
                            with m.Else():
                                m.d.sync += [pk[pn].eq(dlit), pn.eq(pn + 1)]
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
                            m.d.sync += st.eq(S.LD_W)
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
            with m.Case(S.LD_W):
                # flush the partial literal word of a long clause
                with m.If((ld_len >= 4) & (pn != 0)):
                    awrite(ld_c + 1 + ld_wi, Cat(pk[0], pk[1], pk[2], pk[3], Const(0, LB)))
                    m.d.sync += ld_wi.eq(ld_wi + 1)
                m.d.sync += st.eq(S.LD_HDR)
            with m.Case(S.LD_HDR):
                with m.If(ld_len == 3):
                    m.d.sync += lk_rest.eq(Cat(ld_l0, ld_l1, Const(1, 1), pk[0]))
                with m.Else():
                    m.d.sync += lk_rest.eq(Cat(ld_l0, ld_l1, Const(0, 1), ld_len[:LENB],
                                               Const(0, 4)))
                m.d.sync += [lk_c.eq(ld_c), lk_ret.eq(S.LD_END), st.eq(S.LK0)]
            with m.Case(S.LD_END):
                m.d.sync += [ld_c.eq(ld_c + 1 + ld_wi), ld_len.eq(0), pn.eq(0), ld_wi.eq(0),
                             st.eq(S.IDLE)]

            # ---------------- link clause lk_c (W0 upper bits lk_rest) ----------------
            with m.Case(S.LK0):
                m.d.comb += hr.addr.eq(lk_rest[0:13])
                m.d.sync += st.eq(S.LK1)
            with m.Case(S.LK1):
                m.d.comb += [hw.addr.eq(lk_rest[0:13]), hw.data.eq(Cat(Const(0, 1), lk_c)),
                             hw.en.eq(1)]
                m.d.sync += [lk_h0.eq(hr.data), st.eq(S.LK2)]
            with m.Case(S.LK2):
                m.d.comb += hr.addr.eq(lk_rest[13:26])
                m.d.sync += st.eq(S.LK3)
            with m.Case(S.LK3):
                m.d.comb += [hw.addr.eq(lk_rest[13:26]), hw.data.eq(Cat(Const(1, 1), lk_c)),
                             hw.en.eq(1)]
                m.d.sync += [lk_h1.eq(hr.data), st.eq(S.LK4)]
            with m.Case(S.LK4):
                awrite(lk_c, Cat(lk_h0, lk_h1, lk_rest))
                m.d.sync += st.eq(lk_ret)

            # ---------------- start ----------------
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
            with m.Case(S.U_RD):
                with m.If(ui == nunits):
                    m.d.sync += [st.eq(S.P_NEXT), qhead.eq(0)]
                with m.Else():
                    m.d.comb += tr.addr.eq(ui)
                    m.d.sync += st.eq(S.U_VAL)
            with m.Case(S.U_VAL):
                m.d.comb += vr.addr.eq(var(tr.data))
                m.d.sync += [fc_lit.eq(tr.data), st.eq(S.U_CHK)]
            with m.Case(S.U_CHK):
                m.d.sync += ui.eq(ui + 1)
                with m.If(lit_false(fc_lit, vr.data)):
                    m.d.sync += st.eq(S.UNSAT)
                with m.Else():
                    with m.If(~vr.data[1]):
                        enqueue(fc_lit, 0, 0)
                    m.d.sync += st.eq(S.U_RD)

            # ---------------- propagation ----------------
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
                m.d.sync += [cur.eq(hr.data), st.eq(S.V0)]
            with m.Case(S.V0):
                with m.If(cur == 0):
                    m.d.sync += st.eq(S.P_NEXT)
                with m.Else():
                    m.d.comb += ar.addr.eq(cc)
                    m.d.sync += st.eq(S.VD)
            with m.Case(S.VD):
                # arena word of clause `cur` arrives: capture it, read watch values
                visit_comb(ar.data, cur)
                visit_sync(ar.data, cur)
            with m.Case(S.VE):
                # always start reading the next clause of the list, and the head of lit2
                m.d.comb += [ar.addr.eq(nxt[1:]), hr.addr.eq(wcur[59:72])]
                ov = Signal(2)
                l2v = Signal(2)
                lit2 = wcur[59:72]
                m.d.comb += [ov.eq(vr.data), l2v.eq(vrs[1].data)]
                m.d.sync += other_v.eq(ov)
                short = wcur[58]
                clen = wcur[59:68]
                blocked = lit_true(other, ov)
                unit = Signal()
                m.d.comb += unit.eq(~ov[1] & Mux(short, lit_false(lit2, l2v), clen == 2))
                enqueue_addr(other, dl, cc)
                with m.If(blocked | unit):
                    with m.If(unit):
                        enqueue_en()
                    m.d.sync += [prev_head.eq(0), prev_c.eq(cc), prev_s.eq(cs), prev_w.eq(wcur),
                                 cur.eq(nxt)]
                    with m.If(nxt == 0):
                        m.d.sync += st.eq(S.P_NEXT)
                    with m.Else():
                        m.d.sync += st.eq(S.VD)
                with m.Elif(short & ~lit_false(lit2, l2v)):
                    m.d.sync += [fq.eq(lit2), fshort.eq(1), st.eq(S.MH)]
                with m.Elif(short | (clen == 2)):
                    m.d.sync += [confl.eq(cc), st.eq(S.A_INIT)]
                with m.Else():
                    # long clause: scan literal words
                    m.d.sync += [kw.eq(0), nlw.eq(lw(clen)), srem.eq(clen - 2),
                                 sb_v.eq(0), sc_v.eq(0), fshort.eq(0), st.eq(S.SCAN)]
            with m.Case(S.SCAN):
                a_v = Signal()
                m.d.comb += [a_v.eq(kw < nlw), ar.addr.eq(cc + 1 + kw)]
                m.d.sync += [sb_v.eq(a_v), sb_kw.eq(kw), sb_rem.eq(srem)]
                with m.If(a_v):
                    m.d.sync += [kw.eq(kw + 1), srem.eq(srem - 5)]
                # stage B: literal word arrives, read 5 values
                for j in range(5):
                    m.d.comb += vrs[j].addr.eq(var(ar.data[13 * j:13 * j + 13]))
                m.d.sync += [sc_v.eq(sb_v), sc_kw.eq(sb_kw), sc_rem.eq(sb_rem),
                             sc_w.eq(ar.data[0:65])]
                # stage C
                oks = []
                for j in range(5):
                    lj = sc_w[13 * j:13 * j + 13]
                    oks.append((sc_rem > j) & ~lit_false(lj, vrs[j].data))
                found = Signal()
                m.d.comb += found.eq(sc_v & (oks[0] | oks[1] | oks[2] | oks[3] | oks[4]))
                with m.If(found):
                    sel_j = Signal(3)
                    with m.If(oks[0]):
                        m.d.comb += sel_j.eq(0)
                    with m.Elif(oks[1]):
                        m.d.comb += sel_j.eq(1)
                    with m.Elif(oks[2]):
                        m.d.comb += sel_j.eq(2)
                    with m.Elif(oks[3]):
                        m.d.comb += sel_j.eq(3)
                    with m.Else():
                        m.d.comb += sel_j.eq(4)
                    lits = Array(sc_w[13 * j:13 * j + 13] for j in range(5))
                    m.d.sync += [fq.eq(lits[sel_j]), fj.eq(sel_j), fkw.eq(sc_kw),
                                 fword.eq(sc_w), st.eq(S.M0)]
                with m.Elif(~a_v & ~sb_v & ~sc_v):
                    m.d.sync += st.eq(S.NOREP)
            with m.Case(S.M0):
                with m.If(~fshort):
                    words = Array(Cat(*[Mux(j == jj, fl, fword[13 * j:13 * j + 13])
                                        for j in range(5)]) for jj in range(5))
                    awrite(cc + 1 + fkw, words[fj])
                m.d.comb += hr.addr.eq(fq)
                m.d.sync += st.eq(S.MH)
            with m.Case(S.MH):
                m.d.sync += [hq.eq(hr.data), st.eq(S.M1)]
            with m.Case(S.M1):
                # new W0: slot cs gets fq, its next pointer = old head of fq
                tail = Mux(fshort, Cat(Const(1, 1), fl), wcur[58:72])
                lits = Mux(cs, Cat(wcur[32:45], fq), Cat(fq, wcur[45:58]))
                nexts = Mux(cs, Cat(wcur[0:16], hq), Cat(hq, wcur[16:32]))
                neww = Cat(nexts, lits, tail)
                awrite(cc, neww)
                m.d.comb += [hw.addr.eq(fq), hw.data.eq(cur), hw.en.eq(1)]
                with m.If(~prev_head & (prev_c == cc)):
                    m.d.sync += prev_w.eq(neww)
                m.d.sync += st.eq(S.M2)
            with m.Case(S.M2):
                with m.If(prev_head):
                    m.d.comb += [hw.addr.eq(fl), hw.data.eq(nxt), hw.en.eq(1)]
                with m.Else():
                    pw = w_setnext(prev_w, prev_s, nxt)
                    awrite(prev_c, pw)
                    m.d.sync += prev_w.eq(pw)
                m.d.sync += cur.eq(nxt)
                with m.If(nxt == 0):
                    m.d.sync += st.eq(S.P_NEXT)
                with m.Elif(~prev_head & (nxt[1:] == prev_c)):
                    m.d.sync += st.eq(S.V0)
                with m.Else():
                    m.d.comb += ar.addr.eq(nxt[1:])
                    m.d.sync += st.eq(S.VD)
            with m.Case(S.NOREP):
                enqueue_addr(other, dl, cc)
                with m.If(~other_v[1]):
                    enqueue_en()
                    m.d.sync += [prev_head.eq(0), prev_c.eq(cc), prev_s.eq(cs), prev_w.eq(wcur),
                                 cur.eq(nxt), st.eq(S.V0)]
                with m.Else():
                    m.d.sync += [confl.eq(cc), st.eq(S.A_INIT)]

            # ---------------- conflict analysis ----------------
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
                m.d.sync += st.eq(S.A_CL1)
            with m.Case(S.A_CL1):
                w = ar.data
                with m.If(w[58]):
                    m.d.sync += [fd_w.eq(Cat(w[32:58], w[59:72])), fd_k.eq(3), fd_n.eq(3)]
                with m.Else():
                    m.d.sync += [fd_w.eq(w[32:58]), fd_k.eq(2), fd_n.eq(w[59:68])]
                m.d.sync += [fd_addr.eq(cl + 1), s3_v.eq(0), s4_v.eq(0), lm_v.eq(0), l4_v.eq(0),
                             st.eq(S.A_FEED)]
            with m.Case(S.A_FEED):
                emit = Signal()
                elit = Signal(LB)
                m.d.comb += [emit.eq(fd_n != 0), elit.eq(fd_w[0:13])]
                with m.If(emit):
                    m.d.sync += fd_n.eq(fd_n - 1)
                    with m.If(fd_k == 1):
                        # last literal of this word: next word arrives next cycle
                        m.d.comb += ar.addr.eq(fd_addr)
                        m.d.sync += [fd_addr.eq(fd_addr + 1), fd_k.eq(0)]
                    with m.Elif(fd_k == 0):
                        pass
                    with m.Else():
                        m.d.sync += [fd_w.eq(fd_w >> 13), fd_k.eq(fd_k - 1)]
                with m.If(fd_k == 0):
                    # word read last cycle: take it (emit its first literal now)
                    m.d.comb += elit.eq(ar.data[0:13])
                    with m.If(emit):
                        m.d.sync += [fd_w.eq(ar.data[13:65]), fd_k.eq(4)]
                        with m.If(fd_n == 1):
                            pass
                # NB: when fd_k == 0 and this is the word's only remaining literal,
                # fd_k becomes 4 but fd_n reaches 0, so nothing more is emitted.
                with m.If((fd_k == 0) & emit):
                    # if exactly one literal of the new word is consumed and it is the
                    # 5th-from-last, next word read is handled by fd_k countdown
                    pass
                m.d.comb += [snr.addr.eq(var(elit)), lvr.addr.eq(var(elit))]
                m.d.sync += [s3_v.eq(emit & (var(elit) != pvar)), s3_lit.eq(elit)]
                s3var = var(s3_lit)
                fwd_seen = lm_v & (lm_var == s3var)
                new = s3_v & ~snr.data & ~fwd_seen & (lvr.data != 0)
                m.d.sync += [lm_v.eq(new), lm_var.eq(s3var), s4_v.eq(0)]
                m.d.comb += [
                    snw.addr.eq(s3var), snw.data.eq(1),
                    bbw.addr.eq(nbump), bbw.data.eq(s3var),
                    lbw.addr.eq(lidx), lbw.data.eq(s3_lit),
                    lmr.addr.eq(lvr.data),
                    lmw.addr.eq(s4_lvl), lmw.data.eq(lbd_stamp),
                ]
                with m.If(new):
                    m.d.comb += [snw.en.eq(1), bbw.en.eq(1)]
                    m.d.sync += nbump.eq(nbump + 1)
                    with m.If(lvr.data == dl):
                        m.d.sync += counter.eq(counter + 1)
                    with m.Else():
                        m.d.comb += lbw.en.eq(1)
                        m.d.sync += [lidx.eq(lidx + 1), s4_v.eq(1), s4_lvl.eq(lvr.data)]
                        with m.If(lvr.data > btl):
                            m.d.sync += [btl.eq(lvr.data), bt_pos.eq(lidx), bt_lit.eq(s3_lit)]
                fwd_lvl = l4_v & (l4_lvl == s4_lvl)
                newl = s4_v & (lmr.data != lbd_stamp) & ~fwd_lvl
                m.d.sync += [l4_v.eq(newl), l4_lvl.eq(s4_lvl)]
                with m.If(newl):
                    m.d.comb += lmw.en.eq(1)
                    m.d.sync += lbd.eq(lbd + 1)
                with m.If(~emit & ~s3_v & ~s4_v):
                    m.d.sync += [t1_v.eq(0), t2_v.eq(0), st.eq(S.A_TRAIL)]
            with m.Case(S.A_TRAIL):
                m.d.comb += tr.addr.eq(ti)
                m.d.sync += [t1_v.eq(1), t1_idx.eq(ti), ti.eq(ti - 1)]
                m.d.comb += snr.addr.eq(var(tr.data))
                m.d.sync += [t2_v.eq(t1_v), t2_idx.eq(t1_idx), t2_lit.eq(tr.data)]
                m.d.comb += [snw.addr.eq(var(t2_lit)), snw.data.eq(0), rsr.addr.eq(var(t2_lit))]
                with m.If(t2_v & snr.data):
                    m.d.comb += snw.en.eq(1)
                    m.d.sync += [counter.eq(counter - 1), ti.eq(t2_idx - 1)]
                    with m.If(counter == 1):
                        m.d.sync += [uip.eq(t2_lit ^ 1), st.eq(S.A_DONE)]
                    with m.Else():
                        m.d.sync += [pvar.eq(var(t2_lit)), st.eq(S.A_RS)]
            with m.Case(S.A_RS):
                m.d.sync += [cl.eq(rsr.data), st.eq(S.A_CL)]
            with m.Case(S.A_DONE):
                m.d.sync += [wk.eq(1), wb_v.eq(0), wc_v.eq(0), pn.eq(0), wptr.eq(free + 1),
                             nolearn.eq(lidx > MAXLEN), st.eq(S.A_WR)]
            with m.Case(S.A_WR):
                av = Signal()
                m.d.comb += [av.eq(wk < lidx), lbr.addr.eq(wk)]
                m.d.sync += [wb_v.eq(av), wb_k.eq(wk)]
                with m.If(av):
                    m.d.sync += wk.eq(wk + 1)
                m.d.sync += [wc_v.eq(wb_v), wc_k.eq(wb_k), wc_lit.eq(lbr.data)]
                m.d.comb += [snw.addr.eq(var(wc_lit)), snw.data.eq(0)]
                with m.If(wc_v):
                    m.d.comb += snw.en.eq(1)
                    with m.If((wc_k != bt_pos) & ~nolearn):
                        with m.If(pn == 4):
                            awrite(wptr, Cat(pk[0], pk[1], pk[2], pk[3], wc_lit))
                            m.d.sync += [pn.eq(0), wptr.eq(wptr + 1)]
                        with m.Else():
                            m.d.sync += [pk[pn].eq(wc_lit), pn.eq(pn + 1)]
                with m.If(~av & ~wb_v & ~wc_v):
                    m.d.sync += st.eq(S.A_WR2)
            with m.Case(S.A_WR2):
                with m.If(~nolearn & (pn != 0)):
                    awrite(wptr, Cat(pk[0], pk[1], pk[2], pk[3], Const(0, LB)))
                m.d.sync += [bi.eq(0), st.eq(S.B_RD)]

            # ---------------- VMTF bump ----------------
            with m.Case(S.B_RD):
                with m.If(bi == nbump):
                    m.d.sync += [bt_ret.eq(S.L_0), st.eq(S.BT0)]
                    with m.If(nolearn):
                        m.d.sync += btl.eq(0)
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
                with m.If(qpr.data != 0):
                    m.d.comb += [qnw.addr.eq(qpr.data), qnw.data.eq(qnr.data), qnw.en.eq(1)]
                m.d.comb += [qpw.addr.eq(qnr.data), qpw.data.eq(qpr.data), qpw.en.eq(1)]
                m.d.sync += st.eq(S.B_3)
            with m.Case(S.B_3):
                m.d.comb += [
                    qnw.addr.eq(qlast), qnw.data.eq(bu), qnw.en.eq(1),
                    qpw.addr.eq(bu), qpw.data.eq(qlast), qpw.en.eq(1),
                    stw.addr.eq(bu), stw.data.eq(stamp_ctr + 1), stw.en.eq(1),
                ]
                m.d.sync += [stamp_ctr.eq(stamp_ctr + 1), qlast.eq(bu), st.eq(S.B_RD)]

            # ---------------- backtrack ----------------
            with m.Case(S.BT0):
                with m.If(dl == btl):
                    m.d.sync += st.eq(bt_ret)
                with m.Else():
                    m.d.comb += tlr.addr.eq(btl + 1)
                    m.d.sync += st.eq(S.BT1)
            with m.Case(S.BT1):
                m.d.sync += [tpos.eq(tlr.data), bn.eq(trail_len - tlr.data),
                             bti.eq(trail_len - 1), bb_v.eq(0), bc_v.eq(0), st.eq(S.BT_LOOP)]
            with m.Case(S.BT_LOOP):
                bav = Signal()
                m.d.comb += [bav.eq(bn != 0), tr.addr.eq(bti)]
                m.d.sync += bb_v.eq(bav)
                with m.If(bav):
                    m.d.sync += [bti.eq(bti - 1), bn.eq(bn - 1)]
                with m.If(bb_v):
                    m.d.comb += [
                        vw.addr.eq(var(tr.data)), vw.data.eq(0), vw.en.eq(1),
                        phw.addr.eq(var(tr.data)), phw.data.eq(~tr.data[0]), phw.en.eq(1),
                    ]
                m.d.comb += str_.addr.eq(var(tr.data))
                m.d.sync += [bc_v.eq(bb_v), bc_var.eq(var(tr.data))]
                with m.If(bc_v & (str_.data > search_stamp)):
                    m.d.sync += [search.eq(bc_var), search_stamp.eq(str_.data)]
                with m.If(~bav & ~bb_v & ~bc_v):
                    m.d.sync += [trail_len.eq(tpos), qhead.eq(tpos), dl.eq(btl), st.eq(bt_ret)]

            # ---------------- learn ----------------
            with m.Case(S.L_0):
                with m.If(nolearn):
                    m.d.sync += st.eq(S.POST)
                with m.Elif(lidx == 1):
                    enqueue(uip, 0, 0)
                    m.d.sync += st.eq(S.POST)
                with m.Else():
                    m.d.sync += [lk_c.eq(free),
                                 lk_rest.eq(Cat(uip, bt_lit, Const(0, 1), lidx[:LENB], Const(1, 1),
                                                Mux(lbd > 7, 7, lbd[:3]))),
                                 lk_ret.eq(S.L_1), st.eq(S.LK0)]
            with m.Case(S.L_1):
                enqueue(uip, dl, free)
                m.d.sync += [free.eq(free + 1 + lw(lidx[:LENB])),
                             nlearned.eq(nlearned + 1), st.eq(S.POST)]
            with m.Case(S.POST):
                m.d.sync += [n_confl.eq(n_confl + 1), rs_cnt.eq(rs_cnt + 1), rd_cnt.eq(rd_cnt + 1)]
                with m.If(must_reduce | (rs_cnt + 1 >= rs_lim)):
                    m.d.sync += [btl.eq(0), bt_ret.eq(S.RS_1), st.eq(S.BT0), rs_cnt.eq(0)]
                    with m.If((lu_u & -lu_u) == lu_v):
                        m.d.sync += [lu_u.eq(lu_u + 1), lu_v.eq(1)]
                    with m.Else():
                        m.d.sync += lu_v.eq(lu_v << 1)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)
            with m.Case(S.RS_1):
                with m.If(must_reduce):
                    m.d.sync += [ra.eq(orig_end), st.eq(S.R_HIST)]
                    for i in range(8):
                        m.d.sync += hist[i].eq(0)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)

            # ---------------- reduce (level 0) ----------------
            with m.Case(S.R_HIST):
                with m.If(ra >= free):
                    m.d.sync += [rt_j.eq(0), cum.eq(0), thr.eq(7), quota.eq(0),
                                 thr_found.eq(0), st.eq(S.R_THR)]
                with m.Else():
                    m.d.comb += ar.addr.eq(ra)
                    m.d.sync += st.eq(S.R_HIST2)
            with m.Case(S.R_HIST2):
                m.d.sync += [rw.eq(ar.data), st.eq(S.R_HIST3)]
            with m.Case(S.R_HIST3):
                w = rw
                m.d.sync += [hist[w[69:72]].eq(hist[w[69:72]] + 1),
                             ra.eq(ra + nwords(w[58], w[59:68])), st.eq(S.R_HIST)]
            with m.Case(S.R_THR):
                keep = nlearned >> 1
                with m.If(rt_j == 8):
                    m.d.sync += [hi.eq(0), st.eq(S.R_HEADS)]
                with m.Else():
                    ncum = cum + hist[rt_j[:3]]
                    m.d.sync += [cum.eq(ncum), rt_j.eq(rt_j + 1)]
                    with m.If(~thr_found & (ncum >= keep)):
                        m.d.sync += [thr.eq(rt_j[:3]), quota.eq(ncum - keep), thr_found.eq(1)]
            with m.Case(S.R_HEADS):
                m.d.comb += [hw.addr.eq(hi), hw.data.eq(0), hw.en.eq(1)]
                m.d.sync += hi.eq(hi + 1)
                with m.If(hi == 2 * nvars + 1):
                    m.d.sync += [src.eq(self.astart), dst.eq(self.astart), eqdel.eq(0),
                                 kept.eq(0), st.eq(S.R_WALK)]
            with m.Case(S.R_WALK):
                with m.If(src >= free):
                    m.d.sync += st.eq(S.R_END)
                with m.Else():
                    m.d.comb += ar.addr.eq(src)
                    m.d.sync += st.eq(S.R_W2)
            with m.Case(S.R_W2):
                m.d.sync += [rw.eq(ar.data), st.eq(S.R_W3)]
            with m.Case(S.R_W3):
                w = rw
                hshort = w[58]
                hlearn = ~hshort & w[68]
                hlbd = w[69:72]
                nwd = nwords(hshort, w[59:68])
                m.d.sync += [rnw.eq(nwd), lk_rest.eq(w[32:72])]
                is_eq = hlearn & (hlbd == thr)
                dele = hlearn & ((hlbd > thr) | (is_eq & (eqdel < quota)))
                with m.If(is_eq & (eqdel < quota)):
                    m.d.sync += eqdel.eq(eqdel + 1)
                with m.If(dele):
                    m.d.sync += [src.eq(src + nwd), st.eq(S.R_WALK)]
                with m.Else():
                    with m.If(hlearn):
                        m.d.sync += kept.eq(kept + 1)
                    m.d.sync += [cp_n.eq(Mux(src == dst, 0, nwd - 1)), cj.eq(0), cb_v.eq(0), cw_v.eq(0),
                                 st.eq(S.R_COPY)]
            with m.Case(S.R_COPY):
                cav = Signal()
                m.d.comb += [cav.eq(cj < cp_n), ar.addr.eq(src + 1 + cj)]
                m.d.sync += [cb_v.eq(cav), cb_j.eq(cj)]
                with m.If(cav):
                    m.d.sync += cj.eq(cj + 1)
                m.d.sync += [cw_v.eq(cb_v), cw_j.eq(cb_j), cw_d.eq(ar.data)]
                with m.If(cw_v):
                    awrite(dst + 1 + cw_j, cw_d)
                with m.If(~cav & ~cb_v & ~cw_v):
                    m.d.sync += [lk_c.eq(dst), lk_ret.eq(S.R_LNK), st.eq(S.LK0)]
            with m.Case(S.R_LNK):
                m.d.sync += [src.eq(src + rnw), dst.eq(dst + rnw), st.eq(S.R_WALK)]
            with m.Case(S.R_END):
                m.d.sync += [free.eq(dst), nlearned.eq(kept), rd_cnt.eq(0),
                             rd_lim.eq(rd_lim + self.reduce_inc)]
                with m.If((dst + 4 + (nvars >> 2)) >= LIMIT):
                    with m.If(kept == 0):
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(INFO_NOROOM)]
                    with m.Else():
                        m.d.sync += [ra.eq(orig_end), st.eq(S.R_HIST)]
                        for i in range(8):
                            m.d.sync += hist[i].eq(0)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)

            # ---------------- decide ----------------
            with m.Case(S.D_0):
                with m.If(search == 0):
                    m.d.sync += [st.eq(S.K_0), iq.eq(1)]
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

            # ---------------- SAT self-check ----------------
            with m.Case(S.K_0):
                m.d.comb += vr.addr.eq(iq)
                m.d.sync += st.eq(S.K_1)
            with m.Case(S.K_1):
                with m.If(~vr.data[1]):
                    m.d.sync += [st.eq(S.GIVEUP), info.eq(INFO_UNASSIGNED)]
                with m.Elif(iq >= nvars):
                    m.d.sync += [st.eq(S.F_0), fc_a.eq(self.astart)]
                with m.Else():
                    m.d.sync += [iq.eq(iq + 1), st.eq(S.K_0)]
            with m.Case(S.F_0):
                with m.If(fc_a >= orig_end):
                    m.d.sync += st.eq(S.SAT)
                with m.Else():
                    m.d.comb += ar.addr.eq(fc_a)
                    m.d.sync += [st.eq(S.F_1), fc_k.eq(0), fc_ok.eq(0), fc_wi.eq(0), fc_j.eq(0)]
            with m.Case(S.F_1):
                m.d.sync += [fc_w0.eq(ar.data), fc_len.eq(Mux(ar.data[58], 3, ar.data[59:68])),
                             st.eq(S.F_2)]
            with m.Case(S.F_2):
                with m.If(fc_k == fc_len):
                    with m.If(fc_ok):
                        m.d.sync += [fc_a.eq(fc_a + nwords(fc_w0[58], fc_w0[59:68])), st.eq(S.F_0)]
                    with m.Else():
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(INFO_SELFCHECK)]
                with m.Else():
                    m.d.comb += ar.addr.eq(fc_a + 1 + fc_wi)
                    m.d.sync += st.eq(S.F_3)
            with m.Case(S.F_3):
                wl = Array(ar.data[13 * j:13 * j + 13] for j in range(5))
                l_ = Signal(LB)
                with m.If(fc_k == 0):
                    m.d.comb += l_.eq(fc_w0[32:45])
                with m.Elif(fc_k == 1):
                    m.d.comb += l_.eq(fc_w0[45:58])
                with m.Elif(fc_w0[58]):
                    m.d.comb += l_.eq(fc_w0[59:72])
                with m.Else():
                    m.d.comb += l_.eq(wl[fc_j])
                    with m.If(fc_j == 4):
                        m.d.sync += [fc_j.eq(0), fc_wi.eq(fc_wi + 1)]
                    with m.Else():
                        m.d.sync += fc_j.eq(fc_j + 1)
                m.d.comb += vr.addr.eq(var(l_))
                m.d.sync += [fc_lit.eq(l_), st.eq(S.F_4)]
            with m.Case(S.F_4):
                with m.If(lit_true(fc_lit, vr.data)):
                    m.d.sync += fc_ok.eq(1)
                m.d.sync += [fc_k.eq(fc_k + 1), st.eq(S.F_2)]

            # ---------------- results ----------------
            with m.Case(S.SAT):
                m.d.comb += [self.done.eq(1), self.result.eq(1)]
                m.d.sync += [result.eq(1), st.eq(S.HALT)]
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

        with m.If(self.abort & (st != S.CLEAR) & ((st != S.IDLE) | dirty)):
            m.d.sync += [st.eq(S.CLEAR), clr.eq(0), dirty.eq(0), start_pend.eq(0)]

        return m
