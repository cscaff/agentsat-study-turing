"""Team Turing CDCL SAT solver, v23 = solver22 with phpcheck2 (rule P + rule E, exactly-one parity).

Team Turing CDCL SAT solver, v19 = v19a with a faster SLS pipeline (same flip sequence):
per-variable occurrence-start word (one read per flip), parity in the unsat-list entry (w0 read
issued during the stale check), one-cycle weighted choice, next pick overlapping the visit drain.

v19a notes:

v19a = v18 with SLS:CDCL 7:1 (was 3:1) and the threshold at > 450 vars.

v18 notes:

v18 = v17 with a 3:1 SLS:CDCL slice ratio when the instance is
SLS-eligible, has > 510 vars and a clause with >= 4 literals (k=6 family); 1:1 otherwise.

v17 notes:

v17 = v16 with larger SLS caps (<= 1022 vars, <= 12288 original
arena words / 6144 clause indices, <= 16384 literal occurrences) for the k=6 random family.

v16 notes:

v16 (= v15 with the split occurrence array) = v14 with timing fixes (registered arena data on slow paths).

v14 notes:

v14 = v13 with Luby unit 1024 and a 6144-entry occurrence array (Amaranth).

v14: LUBY_UNIT_SHIFT 10 (model: 059 4/4 at 200 s, no loss on the candidates);
SLS occurrence cap 6144 (two memories 4096 + 2048, -1 BRAM).

v13 notes:

v13 = v12 with a faster SLS.

v13: no multipliers (random index / weighted choice by rejection sampling with a
power-of-2 mask), occurrence visits pipelined at 1 per cycle (5 stages, forwarding of
the clause-meta and break-count read-modify-writes), pipelined weight reads, and a
greedier weight table (cb=6) when some clause has >= 4 literals.

v12 notes:

v12 = v11 + probSAT local search, time-sliced.

v12: on small instances (<= SLS_MAXV vars, no unit clauses, original clauses in <= 4096 arena
words, <= SLS_MAXL literals, clause length <= 15) CDCL and SLS alternate in slices of
2**slice_bits cycles (switch at the CDCL decision point D_0 and between SLS flips).
SLS = probSAT (poly break, cb=2.3, 16-entry weight ROM), xorshift32 RNG reset at start.
  clause index ci = (arena address - astart) >> 1 (originals never move; >= 2 words each)
  sv[v]  = {value, break count}           os[lit] = start of lit's occurrence list
  occ[]  = clause indices by literal       cm[ci] = {addr parity, in_list, crit (xor of true vars), true count}
  ul[]   = unsat list (lazy: satisfied entries dropped at pick), nunsat = exact unsat count.
When nunsat == 0 the SLS assignment is copied into the val memory and checked by the
existing self-check (K_*/F_*), so the reported model is always verified.

v11 notes:

v11 = v10 with EVSIDS (binary max-heap) instead of VMTF.

v11: decision heuristic = exponential VSIDS (decay ~0.9017: inc *= 1 + 1/8 - 1/64 per conflict).
  vm[v]   = {pos[ACTB:ACTB+VB], act[0:ACTB]}  (pos 0 = not in the heap; act = 16-bit fixed point)
  heap[i] = variable at heap position i (1-based, max-heap on act), hn = heap size.
  inc_r   = increment with INC_FRAC fractional bits; when its integer part reaches
            2^resc_at, all activities and inc_r are shifted right by resc_shift.
  Lazy heap: decisions pop the top until an unassigned variable is found; every
  unassigned variable is always in the heap (backtrack re-inserts popped ones;
  their indices are collected in bumpbuf during the backtrack walk).

v10: trail entry = {reason clause, literal}; the per-variable reason memory is gone.

v10: trail entry = {reason clause, literal}; the per-variable reason memory is gone.

v9 notes:

v9: backtracking pops trail entries while their level (read from the level
memory) is above the target level; levels are monotone along the trail.

v8 notes:

v8: val word = {seen[3], phase[2], assigned[1], value[0]} (phase = last value);
the separate phase and seen memories are gone. Arena 18K words.

v7 notes:

v7: 16-bit VMTF stamps (queue renumbered by a walk when the counter passes
0xC000), 8-bit LBD level marks, so the stamp and lvlmark memories shrink.

v6 notes:

v6 layout (12-bit literals, 36-bit words):
  w0 = {lbd[33:36], short[32], next1[16:32], next0[0:16]}
  w1 = short: {lit2[24:36], lit1[12:24], lit0[0:12]}   (3-literal original clause, 2 words total)
       long:  {learned[33], len[24:33], lit1, lit0}
  literal words (long clauses): 3 literals each [0:12] [12:24] [24:36]; words = 2 + len//3.

v5 notes:

v5: max 2047 variables (per-variable memories 2048 deep) and a 24K-word arena,
to cut BRAM use (chip share multiplies the score).

v2 notes:

Differences from v1 (solver.py):
  * the clause arena has 36-bit words (BRAM 512x36), 2 literals per word:
        c+0  w0 = {lbd[32:36], next1[16:32], next0[0:16]}   (pointers = c<<1 | slot)
        c+1  w1 = {learned[35], len[26:35], lit1[13:26], lit0[0:13]}
        c+2.. lit words {hi[13:26], lo[0:13]}, literals 2,3 / 4,5 / ...
    a clause takes 2 + (len-1)//2 words; len <= 511.
  * watch visit pipeline: 2 cycles per visit when the other watch is true,
    replacement scan reads 2 literals per cycle (val memory has 2 read ports).
  * pipelined conflict analysis (1 literal/cycle, 1 trail entry/cycle),
    learned literals are collected in a buffer and then written packed.
  * VMTF bump in 3 cycles per variable.
Everything else (VMTF, phase saving, Luby restarts, LBD reduce, abort, SAT
self-check) follows v1.
"""

from amaranth import Array, Cat, Const, Elaboratable, Module, Mux, Signal, signed, unsigned
from amaranth.lib.memory import Memory

from xorgauss import XorGauss
from phpcheck2 import PhpCheck

VB = 11                 # variable index bits
MAXV = (1 << VB) - 1    # 2047
NV = 1 << VB
LB = 12                 # literal width
AB = 15                 # arena word address bits
AS = 18432              # arena words of 36 bits (pointers 16 bits)
PB = AB + 1             # watch pointer bits
AW = 36
ASTART = 2              # first clause address (0 = null pointer)
LENB = 9                # clause length bits (max 511)
MAXLEN = (1 << LENB) - 1
CB = 32
ACTB = 16               # activity bits
INC_FRAC = 8            # fractional bits of the activity increment
SLS_MAXV = 1022         # SLS variable cap (literal index < 2048)
NLIT = 2048
SLS_MAXW = 12288        # SLS cap on original clause arena words (clause index < 6144)
SCB = 13                # SLS clause index bits
SLS_WIDE_V = 450        # above this (and with a clause of >= 4 literals): SLS:CDCL slices 7:1
SCD = 6144              # clause-indexed SLS memories: 4096 + 2048 entries
SLS_MAXL = 16384        # SLS cap on literal occurrences
OCB = 15                # occurrence index bits (0..16384)
BRB = 15                # break count bits
CRB = 10                # crit (variable) bits in the clause meta
CMW = 16                # clause meta {parity, in_list, crit, true count}
SLENB = 4               # SLS max clause length 15
SLS_CB = 2.3            # weight table when all clauses have <= 3 literals
SLS_CB_LONG = 6.0       # weight table when some clause has >= 4 literals


def _wrom(cb):
    return [max(1, int(4095 * (1 + b) ** -cb + 0.5)) for b in range(16)]
MAXDL = 510             # max decision level (forced restart above)
LVB = 9                 # level bits
LUBY_UNIT_SHIFT = 10
REDUCE_FIRST = 2000
REDUCE_INC = 300

INFO_OVERFLOW = 1
INFO_NOROOM = 2
INFO_SELFCHECK = 3
INFO_UNASSIGNED = 4

_STATES = """
CLEAR IDLE LD_W LD_HDR LD_END LK0 LK1 LK2 LK3
INITQ U_RD U_VAL U_CHK
Z0 CW0 CW_END IT0 IT1 IT2 IT_F IT_F2 CN CN2 PF0 PF1 FI FI2 EV EV2 EV3 EV4
S0 S1 S2 S_RM PW PW2 PCH PSEL X0 X1 X2 X3 YA OUT
B_INC RC SU_A SU_B SU_C SU_D SD_A SD_B SD_C SD_D SD_E D_2 D_3 D_4 RI_0 RI_1 RI_2
P_NEXT P_HEAD P_HEAD2 V0 VA VB VC SCAN M0 M1 M2 M3 NOREP
A_INIT A_CL A_CL0 A_CL1 A_FEED A_TRAIL A_RS A_DONE A_WR A_WR2
B_RD B_1 B_2 B_3
BT0 BT_LOOP
L_0 L_1 POST RS_1
R_HIST R_HIST1 R_HIST2W R_HIST2 R_THR R_HEADS R_WALK R_W1 R_W2W R_W2 R_COPY R_LNK R_END
D_0 D_1
K_0 K_1 F_0 F_0B F_1 F_2 F_3 F_4
SAT UNSAT GIVEUP REJECT HALT XWAIT XOVF
""".split()
S = type("S", (), {name: i for i, name in enumerate(_STATES)})
SB = 7


def nwords(n):
    """words used by a clause of length n (n >= 2)"""
    return 2 + ((n - 1) >> 1)


class Solver(Elaboratable):
    max_vars = MAXV
    max_clauses = 60000
    max_lits = 60000
    reduce_first = REDUCE_FIRST
    reduce_inc = REDUCE_INC
    arena_limit = AS
    astart = ASTART
    resc_at = 12            # rescale when inc integer part >= 2**resc_at
    resc_shift = 8
    slice_bits = 20         # CDCL / SLS slice length 2**slice_bits cycles
    sls_cb = SLS_CB
    sls_cb_long = SLS_CB_LONG
    sls_maxl = SLS_MAXL
    dbg_sls_only = 0
    dbg_xor_only = 0        # debug: stop after the XOR pre-phase
    dbg_stop_flips = 0      # debug: stop after N flips with info = flip-sequence hash        # debug: once in SLS, never go back to CDCL
    maxdl = MAXDL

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
        self._mems = {}

        def mem(name, width, depth, nread=1):
            mm = Memory(shape=unsigned(width), depth=depth, init=[])
            m.submodules[name] = mm
            self._mems[name] = mm               # (for simulation checks)
            rps = [mm.read_port() for _ in range(nread)]
            return rps + [mm.write_port()]

        ar, aw = mem("arena", AW, AS)
        hr, hw = mem("head", PB, 2 * NV)
        vr, vr2, vr3, vw = mem("val", 4, NV, nread=3)
        lvr, lvw = mem("level", VB, NV)
        tr, tw = mem("trail", LB + AB, NV)      # {reason, lit}
        trl = tr.data[:LB]
        lmr, lmw = mem("lvlmark", 8, NV)
        bbr, bbw = mem("bumpbuf", LB + 1, NV)   # {lower_level_flag, lit}
        hpr, hpw = mem("heap", VB, NV)          # heap[i] = var
        vmr, vmw = mem("vm", ACTB + VB, NV)     # {pos, act}
        vm_act = vmr.data[:ACTB]
        vm_pos = vmr.data[ACTB:]
        # SLS memories
        svr, svw = mem("sls_var", BRB + 1, SLS_MAXV + 2)
        osr, osw = mem("sls_osv", 3 * OCB, NLIT // 2)   # v19: per var {f0, f1, f2}
        # occurrence array 16384 x 13 (16Kx1 blocks, no output mux)
        oc_raddr = Signal(14)
        oc_rdata = Signal(SCB)
        oc_waddr = Signal(14)
        oc_wdata = Signal(SCB)
        oc_wen = Signal()
        ocr, ocw = mem("sls_occ", SCB, SLS_MAXL)
        m.d.comb += [ocr.addr.eq(oc_raddr), oc_rdata.eq(ocr.data),
                     ocw.addr.eq(oc_waddr), ocw.data.eq(oc_wdata), ocw.en.eq(oc_wen)]

        class _P:
            pass

        def split_mem(name, width):
            """6144-entry memory as 4096 + 2048 (4Kx4 + 2Kx9 shapes); returns read/write proxies"""
            ra, wa_ = mem(name + "a", width, 4096)
            rb, wb = mem(name + "b", width, 2048)
            r = _P(); w = _P()
            r.addr = Signal(SCB, name=name + "_raddr"); r.data = Signal(width, name=name + "_rdata")
            w.addr = Signal(SCB, name=name + "_waddr"); w.data = Signal(width, name=name + "_wdata")
            w.en = Signal(name=name + "_wen")
            sel = Signal(name=name + "_rsel")
            m.d.sync += sel.eq(r.addr[12])
            m.d.comb += [ra.addr.eq(r.addr[:12]), rb.addr.eq(r.addr[:11]),
                         r.data.eq(Mux(sel, rb.data, ra.data)),
                         wa_.addr.eq(w.addr[:12]), wa_.data.eq(w.data), wa_.en.eq(w.en & ~w.addr[12]),
                         wb.addr.eq(w.addr[:11]), wb.data.eq(w.data), wb.en.eq(w.en & w.addr[12])]
            return r, w
        cmr, cmw = split_mem("sls_cm", CMW)
        ulr, ulw = split_mem("sls_ul", SCB + 1)   # v19: {parity, clause index}

        st = Signal(SB, init=S.CLEAR)
        m.submodules.xg = xg = XorGauss()
        self.xg = xg
        # the pre-phase modules clear their marking memories one word per cycle while CLEAR is active
        # (2*NV cycles); this must cover them completely, or stale bits could survive an abort
        import phpcheck2 as _pc, xorgauss as _xg
        assert 2 * NV >= _pc.MTD, "CLEAR too short for the phpcheck matrix"
        assert 2 * NV >= _xg.XV, "CLEAR too short for the xorgauss posmap"
        m.submodules.pc = pc = PhpCheck()      # v21: pigeonhole pre-phase
        self.pc = pc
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

        def w0_next(w, s):
            return Mux(s, w[16:32], w[0:16])

        def w0_set(w, s, p):
            return Mux(s, Cat(w[0:16], p, w[32:36]), Cat(p, w[16:36]))

        def w1_lit(w, s):
            return Mux(s, w[12:24], w[0:12])

        def w1_set(w, s, l):
            return Mux(s, Cat(w[0:12], l, w[24:36]), Cat(l, w[12:36]))

        div3tab = Array(Const(i // 3, LENB) for i in range(1 << LENB))

        def nw(n):
            # words of a long clause of length n: 2 + n//3 (ROM)
            return 2 + div3tab[n[:LENB]]

        def nwh(w0, n):
            # words of the clause whose w0 is `w0` and length field `n`
            return Mux(w0[32], 2, nw(n))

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
        ld_p0 = Signal(LB)
        ld_p1 = Signal(LB)
        ld_pn = Signal(2)
        ld_wi = Signal(LENB)

        lk_c = Signal(AB)
        lk_l0 = Signal(LB)
        lk_l1 = Signal(LB)
        lk_lbd = Signal(4)
        lk_h0 = Signal(PB)
        lk_ret = Signal(SB)

        fl = Signal(LB)
        cur = Signal(PB)
        nxt = Signal(PB)
        cc = Signal(AB)
        cs = Signal()
        m.d.comb += [cc.eq(cur[1:]), cs.eq(cur[0])]
        w0d = Signal(AW)
        w1d = Signal(AW)
        other = Signal(LB)
        other_v = Signal(2)
        clen = Signal(LENB)
        prev_head = Signal()
        prev_c = Signal(AB)
        prev_s = Signal()
        prev_w0 = Signal(AW)
        # scan pipeline
        kw = Signal(LENB)
        nlw = Signal(LENB)
        sb_v = Signal()
        sb_kw = Signal(LENB)
        sc_v = Signal()
        sc_kw = Signal(LENB)
        sc_w = Signal(AW)
        srem = Signal(LENB + 1)
        sb_rem = Signal(LENB + 1)
        sc_rem = Signal(LENB + 1)
        fj = Signal(2)
        fshort = Signal()
        fq = Signal(LB)
        fkw = Signal(LENB)
        fhalf = Signal()
        fword = Signal(AW)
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
        lbd_stamp = Signal(8)
        nbump = Signal(VB + 1)
        # feeder
        ard = Signal(AW)            # arena read data, registered (for slow consumers)
        m.d.sync += ard.eq(ar.data)
        fd_w = Signal(36)
        fd_k = Signal(2)
        fd_short = Signal()
        wp0 = Signal(LB)
        wp1 = Signal(LB)
        wpn = Signal(2)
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
        # trail walk
        ti = Signal(VB + 1)
        t1_v = Signal()
        t1_idx = Signal(VB + 1)
        t2_v = Signal()
        t2_idx = Signal(VB + 1)
        t2_lit = Signal(LB)
        t2_rs = Signal(AB)
        # learned clause write
        wk = Signal(VB + 1)
        wb_v = Signal()
        wb_k = Signal(VB + 1)
        wpend = Signal()
        wlo = Signal(LB)
        wptr = Signal(AB + 1)
        nolearn = Signal()
        # bump
        bi = Signal(VB + 1)
        bu = Signal(VB)
        # EVSIDS heap
        iq = Signal(VB + 1)
        INCW = INC_FRAC + self.resc_at + 2
        inc_r = Signal(INCW)
        inc_i = Signal(ACTB)
        m.d.comb += inc_i.eq(inc_r[INC_FRAC:])
        hn = Signal(VB + 1)          # heap size
        bpos = Signal(VB)
        bsum = Signal(ACTB + 1)
        bact = Signal(ACTB)
        m.d.comb += bact.eq(Mux(bsum[ACTB], (1 << ACTB) - 1, bsum[:ACTB]))
        rv = Signal(VB + 1)
        rc_v = Signal()
        rc_a = Signal(VB)
        su_v = Signal(VB)            # sift-up: variable, activity, hole position
        su_a = Signal(ACTB)
        su_i = Signal(VB + 1)
        su_u = Signal(VB)
        su_ua = Signal(ACTB)
        su_lt = Signal()
        su_ret = Signal(SB)
        sd_x = Signal(VB)            # sift-down: element, activity, hole position
        sd_xa = Signal(ACTB)
        sd_i = Signal(VB + 2)
        sd_c1 = Signal(VB + 2)
        m.d.comb += sd_c1.eq(sd_i << 1)
        sd_u1 = Signal(VB)
        sd_u2 = Signal(VB)
        sd_a1 = Signal(ACTB)
        sd_ba = Signal(ACTB)
        sd_bu = Signal(VB)
        sd_bi = Signal(VB + 2)
        dtop = Signal(VB)
        dtop_v = Signal(4)
        dtop_a = Signal(ACTB)
        # SLS
        rng = Signal(32)
        rng_next = Signal(32)
        _x1 = rng ^ (rng << 13)[:32]
        _x2 = _x1 ^ (_x1 >> 17)
        m.d.comb += rng_next.eq(_x2 ^ (_x2 << 5)[:32])
        sls_ok = Signal()
        sls_built = Signal()
        sls_nl = Signal(OCB + 1)
        sls_long = Signal()
        sl_cnt = Signal(self.slice_bits + 3)
        sl_exp = Signal()           # CDCL slice over (2**slice_bits cycles)
        sl_exp3 = Signal()          # 7 slices over (v19a: 7:1; name kept)
        sl_exp_s = Signal()         # SLS slice over: 7x longer for sls_wide instances
        sls_wide = Signal()         # SLS-eligible, > SLS_WIDE_V vars and some clause >= 4 literals
        m.d.comb += [sl_exp.eq(sl_cnt[self.slice_bits:] != 0),
                     sl_exp3.eq(sl_cnt[self.slice_bits:] == 7),
                     sl_exp_s.eq(Mux(sls_wide, sl_exp3, sl_exp))]
        with m.If(~sl_exp3):
            m.d.sync += sl_cnt.eq(sl_cnt + 1)
        zi = Signal(11)
        z_v = Signal()
        z_a = Signal(VB)
        pacc = Signal(OCB)
        wa = Signal(AB + 1)
        wci = Signal(SCB)
        m.d.comb += wci.eq((wa - self.astart) >> 1)
        wpass = Signal(2)
        it_a = Signal(AB + 1)
        it_short = Signal()
        it_w = Signal(36)
        it_k = Signal(2)
        it_n = Signal(SLENB)
        it_len = Signal(LENB)
        it_wa = Signal(AB + 1)
        it_ret = Signal(SB)
        it_l = Signal(LB)
        it_lit = it_w[0:LB]
        ev_tc = Signal(4)
        ev_crit = Signal(VB)
        ul_n = Signal(SCB + 1)
        nunsat = Signal(SCB + 1)
        p_idx = Signal(SCB)
        p_ci = Signal(SCB)
        p_cm = Signal(CMW)
        p_sum = Signal(16)
        p_r = Signal(16)
        p_j = Signal(4)
        p_j2 = Signal(4)
        cand = Array(Signal(VB, name=f"cand{i}") for i in range(16))
        wt = Array(Signal(12, name=f"wt{i}") for i in range(16))
        cw = Array(Signal(16, name=f"cw{i}") for i in range(16))   # v19: cumulative weights
        p_par = Signal()
        wrom = Array(Const(w, 12) for w in _wrom(self.sls_cb))
        wroml = Array(Const(w, 12) for w in _wrom(self.sls_cb_long))
        sls_k4 = Signal()           # some clause has >= 4 literals: greedier weights

        def smear(x, n):
            y = x[:n]
            for sh in (1, 2, 4, 8):
                y = y | (y >> sh)
            return y
        ul_mask = Signal(SCB + 1)
        m.d.sync += ul_mask.eq(smear(ul_n - 1, SCB + 1))
        pv = Signal()
        pl = Signal(LB)
        q4 = Signal()
        u4 = Signal(VB)
        d4 = Signal()
        lcm_v = Signal()
        lcm_ci = Signal(SCB)
        lcm_d = Signal(CMW)
        lsv_v = Signal()
        lsv_u = Signal(VB)
        lsv_d = Signal(BRB + 1)
        xv = Signal(VB)
        xa = Signal()
        vo = Signal(OCB)
        vmid = Signal(OCB)
        vend = Signal(OCB)
        q1 = Signal()
        q2 = Signal()
        q3 = Signal()
        inc1 = Signal()
        inc2 = Signal()
        ci2 = Signal(SCB)
        u3 = Signal(VB)
        d3 = Signal()
        nins = Signal(VB + 1)        # vars to re-insert after a backtrack (in bumpbuf)
        ri = Signal(VB + 1)
        # backtrack
        bt_ret = Signal(SB)
        tpos = Signal(VB + 1)
        bn = Signal(VB + 1)
        bti = Signal(VB + 1)
        bb_v = Signal()
        bc_v = Signal()
        bc_var = Signal(VB)
        bstop = Signal()
        bb_idx = Signal(VB + 1)
        bc_idx = Signal(VB + 1)
        bc_lit = Signal(LB)
        bd_v = Signal()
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
        r_lbd = Signal(4)
        src = Signal(AB + 1)
        dst = Signal(AB + 1)
        rlen = Signal(LENB)
        cp_n = Signal(LENB + 1)
        cj = Signal(LENB + 1)
        cb_v = Signal()
        cb_j = Signal(LENB + 1)
        hi = Signal(VB + 2)
        n_confl = Signal(CB)
        clr = Signal(VB + 2)
        # self-check
        fc_a = Signal(AB + 1)
        fc_k = Signal(LENB + 1)
        fc_len = Signal(LENB)
        fc_ok = Signal()
        fc_short = Signal()
        fc_w1 = Signal(36)
        fc_wi = Signal(LENB)
        fc_j = Signal(2)
        fc_lit = Signal(LB)

        room_ok = Signal()
        m.d.comb += room_ok.eq((free + 176) < self.arena_limit)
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

        for wp in (aw, hw, vw, lvw, tw, lmw, bbw, hpw, vmw, svw, osw, cmw, ulw):
            m.d.comb += wp.en.eq(0)

        def enqueue(l, level, reason):
            m.d.comb += [
                vw.addr.eq(var(l)), vw.data.eq(Cat(~l[0], 1, ~l[0], 0)), vw.en.eq(1),
                lvw.addr.eq(var(l)), lvw.data.eq(level), lvw.en.eq(1),
                tw.addr.eq(trail_len), tw.data.eq(Cat(l, reason)), tw.en.eq(1),
            ]
            m.d.sync += trail_len.eq(trail_len + 1)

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

        m.d.comb += [xg.clear.eq(st == S.CLEAR), xg.ld_valid.eq(self.load_valid & (st == S.IDLE)),
                     xg.ld_data.eq(self.load_data), xg.nvars.eq(self.nvars)]
        m.d.comb += [pc.clear.eq(st == S.CLEAR), pc.ld_valid.eq(self.load_valid & (st == S.IDLE)),
                     pc.ld_data.eq(self.load_data), pc.nvars.eq(self.nvars)]

        with m.Switch(st):
            # ---------------- clear ----------------
            with m.Case(S.CLEAR):
                m.d.comb += [
                    hw.addr.eq(clr), hw.data.eq(0), hw.en.eq(1),
                    vw.addr.eq(clr), vw.data.eq(0), vw.en.eq(1),
                    lmw.addr.eq(clr), lmw.data.eq(0), lmw.en.eq(1),
                ]
                m.d.sync += clr.eq(clr + 1)
                with m.If(clr == 2 * NV - 1):
                    m.d.sync += st.eq(S.IDLE)
                m.d.sync += [
                    free.eq(self.astart), orig_end.eq(self.astart), trail_len.eq(0),
                    qhead.eq(0), dl.eq(0), nunits.eq(0), empty.eq(0),
                    ovf.eq(0), ld_c.eq(self.astart), ld_len.eq(0), ld_pn.eq(0), ld_wi.eq(0), result.eq(0),
                    info.eq(0), lbd_stamp.eq(0), n_confl.eq(0), sls_nl.eq(0), sls_long.eq(0), sls_k4.eq(0),
                ]

            # ---------------- idle / load ----------------
            with m.Case(S.IDLE):
                with m.If(self.load_valid):
                    m.d.sync += dirty.eq(1)
                    with m.If(d != 0):
                        with m.If((ld_len >= MAXLEN) | (dabs[:VB] == 0) | (dabs[VB:] != 0)
                                  | ((ld_c + 3 + ld_wi) > self.arena_limit)):
                            m.d.sync += ovf.eq(1)
                        with m.Else():
                            m.d.sync += ld_len.eq(ld_len + 1)
                            with m.If(sls_nl <= self.sls_maxl):
                                m.d.sync += sls_nl.eq(sls_nl + 1)
                            with m.If(ld_len >= 15):
                                m.d.sync += sls_long.eq(1)
                            with m.If(ld_len == 3):
                                m.d.sync += sls_k4.eq(1)
                            with m.If(ld_len == 0):
                                m.d.sync += ld_l0.eq(dlit)
                            with m.Elif(ld_len == 1):
                                m.d.sync += ld_l1.eq(dlit)
                            with m.Elif(ld_pn == 0):
                                m.d.sync += [ld_p0.eq(dlit), ld_pn.eq(1)]
                            with m.Elif(ld_pn == 1):
                                m.d.sync += [ld_p1.eq(dlit), ld_pn.eq(2)]
                            with m.Else():
                                awrite(ld_c + 2 + ld_wi, Cat(ld_p0, ld_p1, dlit))
                                m.d.sync += [ld_pn.eq(0), ld_wi.eq(ld_wi + 1)]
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
                        # v22: the arena overflowed, but the pre-phases saw every clause through the
                        # load tap; run them, and reject only if neither proves UNSAT
                        m.d.comb += [xg.go.eq(1), pc.go.eq(1)]
                        m.d.sync += st.eq(S.XOVF)
                    with m.Elif(empty):
                        m.d.sync += st.eq(S.UNSAT)
                    with m.Else():
                        m.d.comb += [xg.go.eq(1), pc.go.eq(1)]
                        m.d.sync += [
                            st.eq(S.XWAIT), iq.eq(1), free.eq(ld_c), orig_end.eq(ld_c),
                            trail_len.eq(0), ui.eq(0), dl.eq(0), qhead.eq(0),
                            hn.eq(nvars), inc_r.eq(1 << INC_FRAC),
                            rng.eq(0x2545F491), sls_built.eq(0), sl_cnt.eq(0),
                            sls_wide.eq((self.nvars > SLS_WIDE_V) & sls_k4),
                            sls_ok.eq((nunits == 0) & (self.nvars <= SLS_MAXV) & (sls_nl <= self.sls_maxl)
                                      & ~sls_long & ((ld_c - self.astart) <= SLS_MAXW)),
                            rs_cnt.eq(0), lu_u.eq(1), lu_v.eq(1),
                            rd_cnt.eq(0), rd_lim.eq(self.reduce_first), nlearned.eq(0),
                            lbd_stamp.eq(0), n_confl.eq(0),
                        ]
            with m.Case(S.LD_W):
                # flush a partial literal word of a long clause
                with m.If((ld_len >= 4) & (ld_pn != 0)):
                    awrite(ld_c + 2 + ld_wi, Cat(ld_p0, Mux(ld_pn == 2, ld_p1, 0), Const(0, LB)))
                    m.d.sync += ld_wi.eq(ld_wi + 1)
                m.d.sync += st.eq(S.LD_HDR)
            with m.Case(S.LD_HDR):
                with m.If(ld_len == 3):
                    awrite(ld_c + 1, Cat(ld_l0, ld_l1, ld_p0))
                    m.d.sync += lk_lbd.eq(1)          # short
                with m.Else():
                    awrite(ld_c + 1, Cat(ld_l0, ld_l1, ld_len[:LENB], Const(0, 3)))
                    m.d.sync += lk_lbd.eq(0)
                m.d.sync += [lk_c.eq(ld_c), lk_l0.eq(ld_l0), lk_l1.eq(ld_l1),
                             lk_ret.eq(S.LD_END), st.eq(S.LK0)]
            with m.Case(S.LD_END):
                m.d.sync += [ld_c.eq(ld_c + 2 + ld_wi), ld_len.eq(0), ld_pn.eq(0), ld_wi.eq(0),
                             st.eq(S.IDLE)]

            # ---------------- link clause lk_c into watch lists ----------------
            with m.Case(S.LK0):
                m.d.comb += hr.addr.eq(lk_l0)
                m.d.sync += st.eq(S.LK1)
            with m.Case(S.LK1):
                m.d.comb += [hw.addr.eq(lk_l0), hw.data.eq(Cat(Const(0, 1), lk_c)), hw.en.eq(1)]
                m.d.sync += [lk_h0.eq(hr.data), st.eq(S.LK2)]
            with m.Case(S.LK2):
                m.d.comb += hr.addr.eq(lk_l1)
                m.d.sync += st.eq(S.LK3)
            with m.Case(S.LK3):
                m.d.comb += [hw.addr.eq(lk_l1), hw.data.eq(Cat(Const(1, 1), lk_c)), hw.en.eq(1)]
                awrite(lk_c, Cat(lk_h0, hr.data, lk_lbd))
                m.d.sync += st.eq(lk_ret)

            # ---------------- start ----------------
            with m.Case(S.INITQ):
                with m.If(iq > nvars):
                    m.d.sync += st.eq(S.U_RD)
                with m.Else():
                    m.d.comb += [
                        hpw.addr.eq(iq), hpw.data.eq(iq), hpw.en.eq(1),
                        vmw.addr.eq(iq), vmw.data.eq(Cat(Const(0, ACTB), iq[:VB])), vmw.en.eq(1),
                    ]
                    m.d.sync += iq.eq(iq + 1)
            with m.Case(S.U_RD):
                with m.If(ui == nunits):
                    m.d.sync += [st.eq(S.P_NEXT), qhead.eq(0)]
                with m.Else():
                    m.d.comb += tr.addr.eq(ui)
                    m.d.sync += st.eq(S.U_VAL)
            with m.Case(S.U_VAL):
                m.d.comb += vr.addr.eq(var(trl))
                m.d.sync += [fc_lit.eq(trl), st.eq(S.U_CHK)]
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
                m.d.comb += hr.addr.eq(trl ^ 1)
                m.d.sync += [fl.eq(trl ^ 1), prev_head.eq(1), st.eq(S.P_HEAD2)]
            with m.Case(S.P_HEAD2):
                m.d.sync += cur.eq(hr.data)
                m.d.comb += ar.addr.eq(hr.data[1:])    # unconditional (timing)
                with m.If(hr.data == 0):
                    m.d.sync += st.eq(S.P_NEXT)
                with m.Else():
                    m.d.sync += st.eq(S.VA)
            with m.Case(S.V0):
                with m.If(cur == 0):
                    m.d.sync += st.eq(S.P_NEXT)
                with m.Else():
                    m.d.comb += ar.addr.eq(cc)
                    m.d.sync += st.eq(S.VA)
            with m.Case(S.VA):
                m.d.comb += ar.addr.eq(cc + 1)
                m.d.sync += [w0d.eq(ar.data), nxt.eq(w0_next(ar.data, cs)), st.eq(S.VB)]
            with m.Case(S.VB):
                oth = w1_lit(ar.data, ~cs)
                m.d.comb += [vr.addr.eq(var(oth)), vr2.addr.eq(var(ar.data[24:36])),
                             ar.addr.eq(nxt[1:])]
                m.d.sync += [w1d.eq(ar.data), other.eq(oth),
                             clen.eq(Mux(w0d[32], 3, ar.data[24:33])), st.eq(S.VC)]
            with m.Case(S.VC):
                m.d.sync += other_v.eq(vr.data)
                blocked = lit_true(other, vr.data)
                vshort = w0d[32]
                lit2 = w1d[24:36]
                unit2 = ~vr.data[1] & Mux(vshort, lit_false(lit2, vr2.data), clen == 2)
                # speculative read of the next clause's w1 (unconditional for timing)
                m.d.comb += ar.addr.eq(nxt[1:] + 1)
                with m.If(blocked | unit2):
                    with m.If(unit2):
                        enqueue(other, dl, cc)
                    m.d.sync += [prev_head.eq(0), prev_c.eq(cc), prev_s.eq(cs), prev_w0.eq(w0d)]
                    with m.If(nxt == 0):
                        m.d.sync += st.eq(S.P_NEXT)
                    with m.Else():
                        # act as VA for the next clause (its w0 was read in VB)
                        m.d.sync += [cur.eq(nxt), w0d.eq(ar.data),
                                     nxt.eq(w0_next(ar.data, nxt[0])), st.eq(S.VB)]
                with m.Elif(vshort & ~lit_false(lit2, vr2.data)):
                    m.d.sync += [fq.eq(lit2), fshort.eq(1), st.eq(S.M0)]
                with m.Elif(vshort | (clen == 2)):
                    m.d.sync += [confl.eq(cc), st.eq(S.A_INIT)]
                with m.Else():
                    m.d.sync += [kw.eq(0), nlw.eq(div3tab[clen]), srem.eq(clen - 2), sb_v.eq(0),
                                 sc_v.eq(0), fshort.eq(0), st.eq(S.SCAN)]
            with m.Case(S.SCAN):
                a_v = Signal()
                m.d.comb += [a_v.eq(kw < nlw), ar.addr.eq(cc + 2 + kw)]
                m.d.sync += [sb_v.eq(a_v), sb_kw.eq(kw), sb_rem.eq(srem)]
                with m.If(a_v):
                    m.d.sync += [kw.eq(kw + 1), srem.eq(srem - 3)]
                # stage B: 3 literals, 3 value reads
                m.d.comb += [vr.addr.eq(var(ar.data[0:12])), vr2.addr.eq(var(ar.data[12:24])),
                             vr3.addr.eq(var(ar.data[24:36]))]
                m.d.sync += [sc_v.eq(sb_v), sc_kw.eq(sb_kw), sc_w.eq(ar.data), sc_rem.eq(sb_rem)]
                # stage C
                ok0 = ~lit_false(sc_w[0:12], vr.data)
                ok1 = (sc_rem > 1) & ~lit_false(sc_w[12:24], vr2.data)
                ok2 = (sc_rem > 2) & ~lit_false(sc_w[24:36], vr3.data)
                with m.If(sc_v & (ok0 | ok1 | ok2)):
                    m.d.sync += [fq.eq(Mux(ok0, sc_w[0:12], Mux(ok1, sc_w[12:24], sc_w[24:36]))),
                                 fj.eq(Mux(ok0, 0, Mux(ok1, 1, 2))),
                                 fkw.eq(sc_kw), fword.eq(sc_w), st.eq(S.M0)]
                with m.Elif(~a_v & ~sb_v & ~sc_v):
                    m.d.sync += st.eq(S.NOREP)
            with m.Case(S.M0):
                with m.If(fshort):
                    # swap: slot cs <- lit2, lit2 <- the false literal
                    awrite(cc + 1, Mux(cs, Cat(w1d[0:12], fq, fl), Cat(fq, w1d[12:24], fl)))
                with m.Else():
                    awrite(cc + 1, w1_set(w1d, cs, fq))
                m.d.comb += hr.addr.eq(fq)
                m.d.sync += st.eq(S.M1)
            with m.Case(S.M1):
                with m.If(~fshort):
                    awrite(cc + 2 + fkw, Mux(fj == 0, Cat(fl, fword[12:36]),
                                             Mux(fj == 1, Cat(fword[0:12], fl, fword[24:36]),
                                                 Cat(fword[0:24], fl))))
                m.d.sync += [hq.eq(hr.data), st.eq(S.M2)]
            with m.Case(S.M2):
                neww0 = w0_set(w0d, cs, hq)
                awrite(cc, neww0)
                m.d.comb += [hw.addr.eq(fq), hw.data.eq(cur), hw.en.eq(1)]
                with m.If(~prev_head & (prev_c == cc)):
                    m.d.sync += prev_w0.eq(neww0)
                m.d.sync += st.eq(S.M3)
            with m.Case(S.M3):
                with m.If(prev_head):
                    m.d.comb += [hw.addr.eq(fl), hw.data.eq(nxt), hw.en.eq(1)]
                with m.Else():
                    pw = w0_set(prev_w0, prev_s, nxt)
                    awrite(prev_c, pw)
                    m.d.sync += prev_w0.eq(pw)
                m.d.sync += cur.eq(nxt)
                with m.If(nxt == 0):
                    m.d.sync += st.eq(S.P_NEXT)
                with m.Elif(~prev_head & (nxt[1:] == prev_c)):
                    m.d.sync += st.eq(S.V0)
                with m.Else():
                    m.d.comb += ar.addr.eq(nxt[1:])
                    m.d.sync += st.eq(S.VA)
            with m.Case(S.NOREP):
                with m.If(~other_v[1]):
                    enqueue(other, dl, cc)
                    m.d.sync += [prev_head.eq(0), prev_c.eq(cc), prev_s.eq(cs), prev_w0.eq(w0d),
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
                m.d.sync += st.eq(S.A_CL0)
            with m.Case(S.A_CL0):
                m.d.comb += ar.addr.eq(cl + 1)
                m.d.sync += [fd_short.eq(ar.data[32]), st.eq(S.A_CL1)]
            with m.Case(S.A_CL1):
                with m.If(fd_short):
                    m.d.sync += [fd_w.eq(ar.data), fd_k.eq(3), fd_n.eq(3)]
                with m.Else():
                    m.d.sync += [fd_w.eq(ar.data[0:24]), fd_k.eq(2), fd_n.eq(ar.data[24:33])]
                m.d.sync += [fd_addr.eq(cl + 2),
                             s3_v.eq(0), s4_v.eq(0), lm_v.eq(0), l4_v.eq(0), st.eq(S.A_FEED)]
            with m.Case(S.A_FEED):
                # --- feeder: one literal per cycle ---
                emit = Signal()
                elit = Signal(LB)
                # v15: literals always come from the fd_w register; a new word costs a bubble
                m.d.comb += [emit.eq((fd_n != 0) & (fd_k != 0)), elit.eq(fd_w[0:12]),
                             ar.addr.eq(fd_addr)]
                with m.If(emit):
                    m.d.sync += fd_n.eq(fd_n - 1)
                    with m.If(fd_k == 1):
                        m.d.sync += [fd_addr.eq(fd_addr + 1), fd_k.eq(0)]
                    with m.Else():
                        m.d.sync += [fd_w.eq(fd_w >> 12), fd_k.eq(fd_k - 1)]
                with m.Elif(fd_n != 0):
                    m.d.sync += [fd_w.eq(ar.data), fd_k.eq(3)]
                # --- S2: read seen / level ---
                m.d.comb += [vr.addr.eq(var(elit)), lvr.addr.eq(var(elit))]
                m.d.sync += [s3_v.eq(emit & (var(elit) != pvar)), s3_lit.eq(elit)]
                # --- S3: decide ---
                s3var = var(s3_lit)
                fwd_seen = lm_v & (lm_var == s3var)
                new = s3_v & ~vr.data[3] & ~fwd_seen & (lvr.data != 0)
                m.d.sync += [lm_v.eq(new), lm_var.eq(s3var)]
                m.d.sync += [s4_v.eq(0)]
                with m.If(new):
                    m.d.comb += [
                        vw.addr.eq(s3var), vw.data.eq(Cat(s3_lit[0], 1, s3_lit[0], 1)), vw.en.eq(1),
                        bbw.addr.eq(nbump), bbw.data.eq(Cat(s3_lit, lvr.data != dl)), bbw.en.eq(1),
                    ]
                    m.d.sync += nbump.eq(nbump + 1)
                    with m.If(lvr.data == dl):
                        m.d.sync += counter.eq(counter + 1)
                    with m.Else():
                        m.d.comb += lmr.addr.eq(lvr.data)
                        m.d.sync += [lidx.eq(lidx + 1), s4_v.eq(1), s4_lvl.eq(lvr.data)]
                        with m.If(lvr.data > btl):
                            m.d.sync += [btl.eq(lvr.data), bt_pos.eq(nbump), bt_lit.eq(s3_lit)]
                # --- S4: LBD ---
                fwd_lvl = l4_v & (l4_lvl == s4_lvl)
                newl = s4_v & (lmr.data != lbd_stamp) & ~fwd_lvl
                m.d.sync += [l4_v.eq(newl), l4_lvl.eq(s4_lvl)]
                with m.If(newl):
                    m.d.comb += [lmw.addr.eq(s4_lvl), lmw.data.eq(lbd_stamp), lmw.en.eq(1)]
                    m.d.sync += lbd.eq(lbd + 1)
                with m.If((fd_n == 0) & ~s3_v & ~s4_v):
                    m.d.sync += [t1_v.eq(0), t2_v.eq(0), st.eq(S.A_TRAIL)]
            with m.Case(S.A_TRAIL):
                # T0: read trail[ti]
                m.d.comb += tr.addr.eq(ti)
                m.d.sync += [t1_v.eq(1), t1_idx.eq(ti), ti.eq(ti - 1)]
                # T1: read seen
                m.d.comb += vr.addr.eq(var(trl))
                m.d.sync += [t2_v.eq(t1_v), t2_idx.eq(t1_idx), t2_lit.eq(trl), t2_rs.eq(tr.data[LB:])]
                # T2: check
                with m.If(t2_v & vr.data[3]):
                    m.d.comb += [vw.addr.eq(var(t2_lit)), vw.data.eq(Cat(~t2_lit[0], 1, ~t2_lit[0], 0)), vw.en.eq(1)]
                    m.d.sync += [counter.eq(counter - 1), ti.eq(t2_idx - 1)]
                    with m.If(counter == 1):
                        m.d.sync += [uip.eq(t2_lit ^ 1), st.eq(S.A_DONE)]
                    with m.Else():
                        m.d.sync += [pvar.eq(var(t2_lit)), cl.eq(t2_rs), st.eq(S.A_CL)]
            with m.Case(S.A_RS):
                m.d.sync += st.eq(S.A_CL)
            with m.Case(S.A_DONE):
                m.d.sync += [wk.eq(0), wb_v.eq(0), wpn.eq(0), wptr.eq(free + 2),
                             nolearn.eq(lidx > MAXLEN), st.eq(S.A_WR)]
            with m.Case(S.A_WR):
                # read learnbuf[wk], clear seen, pack literals (except bt_pos) into words
                av = Signal()
                m.d.comb += [av.eq(wk < nbump), bbr.addr.eq(wk)]
                m.d.sync += [wb_v.eq(av), wb_k.eq(wk)]
                with m.If(av):
                    m.d.sync += wk.eq(wk + 1)
                lbd_ = bbr.data[0:LB]
                with m.If(wb_v & bbr.data[LB]):
                    m.d.comb += [vw.addr.eq(var(lbd_)), vw.data.eq(Cat(lbd_[0], 1, lbd_[0], 0)), vw.en.eq(1)]
                    with m.If((wb_k != bt_pos) & ~nolearn):
                        with m.If(wpn == 0):
                            m.d.sync += [wp0.eq(lbd_), wpn.eq(1)]
                        with m.Elif(wpn == 1):
                            m.d.sync += [wp1.eq(lbd_), wpn.eq(2)]
                        with m.Else():
                            awrite(wptr, Cat(wp0, wp1, lbd_))
                            m.d.sync += [wpn.eq(0), wptr.eq(wptr + 1)]
                with m.If(~av & ~wb_v):
                    m.d.sync += st.eq(S.A_WR2)
            with m.Case(S.A_WR2):
                with m.If(~nolearn & (wpn != 0)):
                    awrite(wptr, Cat(wp0, Mux(wpn == 2, wp1, 0), Const(0, LB)))
                    m.d.sync += [wpn.eq(0), wptr.eq(wptr + 1)]
                with m.Else():
                    with m.If(~nolearn & (lidx >= 2)):
                        awrite(free + 1, Cat(uip, bt_lit, lidx[:LENB], Const(1, 1), Const(0, 2)))
                    m.d.sync += [bi.eq(0), st.eq(S.B_RD)]

            # ---------------- EVSIDS bump ----------------
            with m.Case(S.B_RD):
                m.d.comb += bbr.addr.eq(bi)
                with m.If(bi == nbump):
                    m.d.sync += st.eq(S.B_INC)
                with m.Else():
                    m.d.sync += [bi.eq(bi + 1), st.eq(S.B_1)]
            with m.Case(S.B_1):
                bvar = bbr.data[1:LB]
                m.d.comb += vmr.addr.eq(bvar)
                m.d.sync += [bu.eq(bvar), st.eq(S.B_2)]
            with m.Case(S.B_2):
                m.d.sync += [bpos.eq(vm_pos), bsum.eq(vm_act + inc_i), st.eq(S.B_3)]
            with m.Case(S.B_3):
                m.d.comb += [vmw.addr.eq(bu), vmw.data.eq(Cat(bact, Const(0, VB)))]
                with m.If(bpos == 0):
                    m.d.comb += vmw.en.eq(1)
                    m.d.sync += st.eq(S.B_RD)
                with m.Else():
                    m.d.sync += [su_v.eq(bu), su_a.eq(bact), su_i.eq(bpos), su_ret.eq(S.B_RD),
                                 st.eq(S.SU_A)]
            with m.Case(S.B_INC):
                with m.If(inc_r[INC_FRAC + self.resc_at:] != 0):
                    m.d.sync += [rv.eq(1), rc_v.eq(0), st.eq(S.RC)]
                with m.Else():
                    m.d.sync += [inc_r.eq(inc_r + (inc_r >> 3) - (inc_r >> 6)),
                                 bt_ret.eq(S.L_0), st.eq(S.BT0)]
                    with m.If(nolearn):
                        m.d.sync += btl.eq(0)
            with m.Case(S.RC):
                # rescale: act >>= resc_shift for all variables (read v, write v-1)
                rav = Signal()
                m.d.comb += [rav.eq(rv <= nvars), vmr.addr.eq(rv)]
                m.d.sync += [rc_v.eq(rav), rc_a.eq(rv)]
                with m.If(rav):
                    m.d.sync += rv.eq(rv + 1)
                m.d.comb += [vmw.addr.eq(rc_a), vmw.data.eq(Cat(vm_act >> self.resc_shift, vm_pos)),
                             vmw.en.eq(rc_v)]
                with m.If(~rav & ~rc_v):
                    m.d.sync += [inc_r.eq(inc_r >> self.resc_shift), st.eq(S.B_INC)]

            # ---------------- heap sift-up of su_v (activity su_a) from hole su_i ----------------
            with m.Case(S.SU_A):
                m.d.comb += hpr.addr.eq(su_i >> 1)
                with m.If(su_i == 1):
                    m.d.comb += [hpw.addr.eq(1), hpw.data.eq(su_v), hpw.en.eq(1),
                                 vmw.addr.eq(su_v), vmw.data.eq(Cat(su_a, Const(1, VB))), vmw.en.eq(1)]
                    m.d.sync += st.eq(su_ret)
                with m.Else():
                    m.d.sync += st.eq(S.SU_B)
            with m.Case(S.SU_B):
                m.d.comb += vmr.addr.eq(hpr.data)
                m.d.sync += [su_u.eq(hpr.data), st.eq(S.SU_C)]
            with m.Case(S.SU_C):
                m.d.sync += [su_ua.eq(vm_act), su_lt.eq(vm_act < su_a), st.eq(S.SU_D)]
            with m.Case(S.SU_D):
                sup = su_i >> 1
                m.d.comb += hpr.addr.eq(su_i >> 2)
                with m.If(su_lt):
                    m.d.comb += [hpw.addr.eq(su_i), hpw.data.eq(su_u), hpw.en.eq(1),
                                 vmw.addr.eq(su_u), vmw.data.eq(Cat(su_ua, su_i[:VB])), vmw.en.eq(1)]
                    m.d.sync += [su_i.eq(sup), st.eq(Mux(sup == 1, S.SU_A, S.SU_B))]
                with m.Else():
                    m.d.comb += [hpw.addr.eq(su_i), hpw.data.eq(su_v), hpw.en.eq(1),
                                 vmw.addr.eq(su_v), vmw.data.eq(Cat(su_a, su_i[:VB])), vmw.en.eq(1)]
                    m.d.sync += st.eq(su_ret)

            # ---------------- heap sift-down of sd_x (activity sd_xa) from hole sd_i, size hn ----------------
            with m.Case(S.SD_A):
                m.d.comb += hpr.addr.eq(sd_c1)
                with m.If(sd_c1 > hn):
                    m.d.comb += [hpw.addr.eq(sd_i), hpw.data.eq(sd_x), hpw.en.eq(1),
                                 vmw.addr.eq(sd_x), vmw.data.eq(Cat(sd_xa, sd_i[:VB])), vmw.en.eq(1)]
                    m.d.sync += st.eq(S.D_4)
                with m.Else():
                    m.d.sync += st.eq(S.SD_B)
            with m.Case(S.SD_B):
                m.d.comb += [hpr.addr.eq(sd_c1 + 1), vmr.addr.eq(hpr.data)]
                m.d.sync += [sd_u1.eq(hpr.data), st.eq(S.SD_C)]
            with m.Case(S.SD_C):
                m.d.comb += vmr.addr.eq(hpr.data)
                m.d.sync += [sd_u2.eq(hpr.data), sd_a1.eq(vm_act), st.eq(S.SD_D)]
            with m.Case(S.SD_D):
                pick2 = (sd_c1 < hn) & (vm_act > sd_a1)
                m.d.sync += [sd_ba.eq(Mux(pick2, vm_act, sd_a1)), sd_bu.eq(Mux(pick2, sd_u2, sd_u1)),
                             sd_bi.eq(sd_c1 | pick2), st.eq(S.SD_E)]
            with m.Case(S.SD_E):
                nc1 = sd_bi << 1
                m.d.comb += hpr.addr.eq(nc1)
                with m.If(sd_ba > sd_xa):
                    m.d.comb += [hpw.addr.eq(sd_i), hpw.data.eq(sd_bu), hpw.en.eq(1),
                                 vmw.addr.eq(sd_bu), vmw.data.eq(Cat(sd_ba, sd_i[:VB])), vmw.en.eq(1)]
                    m.d.sync += [sd_i.eq(sd_bi), st.eq(Mux(nc1 > hn, S.SD_A, S.SD_B))]
                with m.Else():
                    m.d.comb += [hpw.addr.eq(sd_i), hpw.data.eq(sd_x), hpw.en.eq(1),
                                 vmw.addr.eq(sd_x), vmw.data.eq(Cat(sd_xa, sd_i[:VB])), vmw.en.eq(1)]
                    m.d.sync += st.eq(S.D_4)

            # ---------------- backtrack ----------------
            with m.Case(S.BT0):
                with m.If(dl == btl):
                    m.d.sync += st.eq(bt_ret)
                with m.Else():
                    m.d.sync += [bti.eq(trail_len - 1), bn.eq(trail_len), tpos.eq(0), bstop.eq(0),
                                 bb_v.eq(0), bc_v.eq(0), bd_v.eq(0), nins.eq(0), st.eq(S.BT_LOOP)]
            with m.Case(S.BT_LOOP):
                # A: read trail[bti]
                bav = Signal()
                m.d.comb += [bav.eq((bn != 0) & ~bstop), tr.addr.eq(bti)]
                m.d.sync += [bb_v.eq(bav), bb_idx.eq(bti)]
                with m.If(bav):
                    m.d.sync += [bti.eq(bti - 1), bn.eq(bn - 1)]
                # B: read level of that variable
                m.d.comb += lvr.addr.eq(var(trl))
                m.d.sync += [bc_v.eq(bb_v), bc_lit.eq(trl), bc_idx.eq(bb_idx)]
                # C: pop if above the target level, else stop here
                m.d.comb += [vw.addr.eq(var(bc_lit)), vw.data.eq(Cat(0, 0, ~bc_lit[0], 0)),
                             vmr.addr.eq(var(bc_lit))]
                m.d.sync += [bd_v.eq(0), bc_var.eq(var(bc_lit))]
                with m.If(bc_v & ~bstop):
                    with m.If(lvr.data > btl):
                        m.d.comb += vw.en.eq(1)
                        m.d.sync += bd_v.eq(1)
                    with m.Else():
                        m.d.sync += [bstop.eq(1), tpos.eq(bc_idx + 1)]
                # D: collect unassigned variables that are not in the heap
                m.d.comb += [bbw.addr.eq(nins), bbw.data.eq(bc_var)]
                with m.If(bd_v & (vm_pos == 0)):
                    m.d.comb += bbw.en.eq(1)
                    m.d.sync += nins.eq(nins + 1)
                with m.If(~bav & ~bb_v & ~bc_v & ~bd_v):
                    m.d.sync += [trail_len.eq(tpos), qhead.eq(tpos), dl.eq(btl), ri.eq(0),
                                 st.eq(S.RI_0)]
            with m.Case(S.RI_0):
                # re-insert the collected variables (sift-up from position hn+1)
                m.d.comb += bbr.addr.eq(ri)
                with m.If(ri == nins):
                    m.d.sync += st.eq(bt_ret)
                with m.Else():
                    m.d.sync += [ri.eq(ri + 1), st.eq(S.RI_1)]
            with m.Case(S.RI_1):
                m.d.comb += vmr.addr.eq(bbr.data[:VB])
                m.d.sync += [su_v.eq(bbr.data[:VB]), st.eq(S.RI_2)]
            with m.Case(S.RI_2):
                m.d.sync += [su_a.eq(vm_act), su_i.eq(hn + 1), hn.eq(hn + 1), su_ret.eq(S.RI_0),
                             st.eq(S.SU_A)]

            # ---------------- learn ----------------
            with m.Case(S.L_0):
                with m.If(nolearn):
                    m.d.sync += st.eq(S.POST)
                with m.Elif(lidx == 1):
                    enqueue(uip, 0, 0)
                    m.d.sync += st.eq(S.POST)
                with m.Else():
                    m.d.sync += [lk_c.eq(free), lk_l0.eq(uip), lk_l1.eq(bt_lit),
                                 lk_lbd.eq(Cat(Const(0, 1), Mux(lbd > 7, 7, lbd[:3]))),
                                 lk_ret.eq(S.L_1), st.eq(S.LK0)]
            with m.Case(S.L_1):
                enqueue(uip, dl, free)
                m.d.sync += [free.eq(free + nw(lidx)), nlearned.eq(nlearned + 1), st.eq(S.POST)]
            with m.Case(S.POST):
              if True:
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
                    for i in range(16):
                        m.d.sync += hist[i].eq(0)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)

            # ---------------- reduce (level 0) ----------------
            with m.Case(S.R_HIST):
                with m.If(ra >= free):
                    m.d.sync += [rt_j.eq(0), cum.eq(0), thr.eq(15), quota.eq(0),
                                 thr_found.eq(0), st.eq(S.R_THR)]
                with m.Else():
                    m.d.comb += ar.addr.eq(ra)
                    m.d.sync += st.eq(S.R_HIST1)
            with m.Case(S.R_HIST1):
                m.d.comb += ar.addr.eq(ra + 1)
                m.d.sync += [r_lbd.eq(ar.data[32:36]), st.eq(S.R_HIST2W)]
            with m.Case(S.R_HIST2W):
                m.d.sync += st.eq(S.R_HIST2)       # w1 is registered into ard
            with m.Case(S.R_HIST2):
                m.d.sync += [hist[r_lbd[1:4]].eq(hist[r_lbd[1:4]] + 1),
                             ra.eq(ra + Mux(r_lbd[0], 2, nw(ard[24:33]))),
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
                    m.d.sync += [src.eq(self.astart), dst.eq(self.astart), eqdel.eq(0),
                                 kept.eq(0), st.eq(S.R_WALK)]
            with m.Case(S.R_WALK):
                with m.If(src >= free):
                    m.d.sync += st.eq(S.R_END)
                with m.Else():
                    m.d.comb += ar.addr.eq(src)
                    m.d.sync += st.eq(S.R_W1)
            with m.Case(S.R_W1):
                m.d.comb += ar.addr.eq(src + 1)
                m.d.sync += [r_lbd.eq(ar.data[32:36]), st.eq(S.R_W2W)]
            with m.Case(S.R_W2W):
                m.d.sync += st.eq(S.R_W2)          # w1 is registered into ard
            with m.Case(S.R_W2):
                h = ard
                hnw = Signal(LENB + 1)
                m.d.comb += hnw.eq(Mux(r_lbd[0], 2, nw(h[24:33])))
                hlearn = ~r_lbd[0] & h[33]
                hl3 = r_lbd[1:4]
                m.d.sync += [rlen.eq(hnw), lk_l0.eq(h[0:12]), lk_l1.eq(h[12:24]), lk_lbd.eq(r_lbd)]
                is_eq = hlearn & (hl3 == thr)
                dele = hlearn & ((hl3 > thr) | (is_eq & (eqdel < quota)))
                with m.If(is_eq & (eqdel < quota)):
                    m.d.sync += eqdel.eq(eqdel + 1)
                with m.If(dele):
                    m.d.sync += [src.eq(src + hnw), st.eq(S.R_WALK)]
                with m.Else():
                    with m.If(hlearn):
                        m.d.sync += kept.eq(kept + 1)
                    # copy words 1.. (w1 and literal words) when moving
                    m.d.sync += [cp_n.eq(Mux(src == dst, 0, hnw - 1)), cj.eq(0), cb_v.eq(0),
                                 st.eq(S.R_COPY)]
            with m.Case(S.R_COPY):
                cav = Signal()
                m.d.comb += [cav.eq(cj < cp_n), ar.addr.eq(src + 1 + cj)]
                m.d.sync += [cb_v.eq(cav), cb_j.eq(cj)]
                with m.If(cav):
                    m.d.sync += cj.eq(cj + 1)
                with m.If(cb_v):
                    awrite(dst + 1 + cb_j, ar.data)
                with m.If(~cav & ~cb_v):
                    m.d.sync += [lk_c.eq(dst), lk_ret.eq(S.R_LNK), st.eq(S.LK0)]
            with m.Case(S.R_LNK):
                m.d.sync += [src.eq(src + rlen), dst.eq(dst + rlen), st.eq(S.R_WALK)]
            with m.Case(S.R_END):
                m.d.sync += [free.eq(dst), nlearned.eq(kept), rd_cnt.eq(0),
                             rd_lim.eq(rd_lim + self.reduce_inc)]
                with m.If((dst + 176) >= self.arena_limit):
                    with m.If(kept == 0):
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(INFO_NOROOM)]
                    with m.Else():
                        m.d.sync += [ra.eq(orig_end), st.eq(S.R_HIST)]
                        for i in range(16):
                            m.d.sync += hist[i].eq(0)
                with m.Else():
                    m.d.sync += st.eq(S.P_NEXT)

            # ---------------- decide ----------------
            with m.Case(S.D_0):
                # pop the heap top until an unassigned variable is found
                m.d.comb += hpr.addr.eq(1)
                with m.If(hn == 0):
                    m.d.sync += [st.eq(S.K_0), iq.eq(1)]
                with m.Elif(sls_ok & sl_exp):
                    m.d.sync += [sl_cnt.eq(0), zi.eq(0), st.eq(Mux(sls_built, S.S0, S.Z0))]
                with m.Else():
                    m.d.sync += st.eq(S.D_1)
            with m.Case(S.D_1):
                m.d.comb += [vr.addr.eq(hpr.data), vmr.addr.eq(hpr.data), hpr.addr.eq(hn)]
                m.d.sync += [dtop.eq(hpr.data), st.eq(S.D_2)]
            with m.Case(S.D_2):
                m.d.comb += vmr.addr.eq(hpr.data)
                m.d.sync += [dtop_v.eq(vr.data), dtop_a.eq(vm_act), sd_x.eq(hpr.data), st.eq(S.D_3)]
            with m.Case(S.D_3):
                m.d.comb += [vmw.addr.eq(dtop), vmw.data.eq(Cat(dtop_a, Const(0, VB))), vmw.en.eq(1)]
                m.d.sync += [sd_xa.eq(vm_act), sd_i.eq(1), hn.eq(hn - 1),
                             st.eq(Mux(hn == 1, S.D_4, S.SD_A))]
            with m.Case(S.D_4):
                with m.If(dtop_v[1]):
                    m.d.sync += st.eq(S.D_0)
                with m.Else():
                    dlit_ = Cat(~dtop_v[2], dtop)
                    enqueue(dlit_, dl + 1, 0)
                    m.d.sync += [dl.eq(dl + 1), st.eq(S.P_NEXT)]

            # ================= SLS (probSAT) =================
            # --- init: os[] = 0, sv[v] = {random value, break 0} ---
            with m.Case(S.Z0):
                m.d.comb += [osw.addr.eq(zi[:10]), osw.data.eq(0), osw.en.eq(1),
                             svw.addr.eq(zi), svw.data.eq(Cat(Const(0, BRB), rng[0])),
                             svw.en.eq(zi <= nvars)]
                m.d.sync += [zi.eq(zi + 1), rng.eq(rng_next)]
                with m.If(zi == NLIT - 1):
                    m.d.sync += [wa.eq(self.astart), wpass.eq(0), ul_n.eq(0), nunsat.eq(0),
                                 st.eq(S.CW0)]
            # --- clause walk over the original clauses ---
            with m.Case(S.CW0):
                with m.If(wa >= orig_end):
                    with m.If(wpass == 0):
                        m.d.sync += [zi.eq(0), pacc.eq(0), st.eq(S.PF0)]
                    with m.Elif(wpass == 1):
                        m.d.sync += [wa.eq(self.astart), wpass.eq(2), st.eq(S.CW0)]
                    with m.Else():
                        m.d.sync += [sls_built.eq(1), st.eq(S.S0)]
                with m.Else():
                    m.d.comb += ar.addr.eq(wa)
                    m.d.sync += [it_a.eq(wa), ev_tc.eq(0), ev_crit.eq(0),
                                 it_ret.eq(Mux(wpass == 0, S.CN, Mux(wpass == 1, S.FI, S.EV))),
                                 st.eq(S.IT1)]
            with m.Case(S.CW_END):
                m.d.sync += [wa.eq(wa + Mux(it_short, 2, nw(it_len))), st.eq(S.CW0)]
            # --- clause literal iterator (arena) ---
            with m.Case(S.IT0):
                m.d.comb += ar.addr.eq(it_a)
                m.d.sync += st.eq(S.IT1)
            with m.Case(S.IT1):
                m.d.comb += ar.addr.eq(it_a + 1)
                m.d.sync += [it_short.eq(ar.data[32]), st.eq(S.IT2)]
            with m.Case(S.IT2):
                with m.If(it_short):
                    m.d.sync += [it_w.eq(ar.data), it_k.eq(3), it_n.eq(3), it_len.eq(3)]
                with m.Else():
                    m.d.sync += [it_w.eq(ar.data[0:24]), it_k.eq(2), it_n.eq(ar.data[24:24 + SLENB]),
                                 it_len.eq(ar.data[24:33])]
                m.d.sync += [it_wa.eq(it_a + 2), st.eq(it_ret)]
            with m.Case(S.IT_F):
                m.d.comb += ar.addr.eq(it_wa)
                m.d.sync += st.eq(S.IT_F2)
            with m.Case(S.IT_F2):
                m.d.sync += [it_w.eq(ar.data), it_k.eq(3), it_wa.eq(it_wa + 1), st.eq(it_ret)]

            def it_body(here, end):
                """returns a context for 'process literal it_lit'"""
                with m.If(it_n == 0):
                    end()
                with m.Elif(it_k == 0):
                    m.d.sync += [it_ret.eq(here), st.eq(S.IT_F)]

            def it_next():
                m.d.sync += [it_n.eq(it_n - 1), it_k.eq(it_k - 1), it_w.eq(it_w >> LB)]

            def to_cw_end():
                m.d.sync += st.eq(S.CW_END)

            # count: os[lit] += 1
            with m.Case(S.CN):
                it_body(S.CN, to_cw_end)
                with m.If((it_n != 0) & (it_k != 0)):
                    m.d.comb += osr.addr.eq(var(it_lit))
                    m.d.sync += [it_l.eq(it_lit), st.eq(S.CN2)]
            with m.Case(S.CN2):
                f0_ = osr.data[0:OCB]
                f1_ = osr.data[OCB:2 * OCB]
                m.d.comb += [osw.addr.eq(var(it_l)), osw.en.eq(1),
                             osw.data.eq(Mux(it_l[0], Cat(f0_, (f1_ + 1)[:OCB], Const(0, OCB)),
                                             Cat((f0_ + 1)[:OCB], f1_, Const(0, OCB))))]
                it_next()
                m.d.sync += st.eq(S.CN)
            # prefix sums: os[j] = end of literal j's list
            with m.Case(S.PF0):
                m.d.comb += osr.addr.eq(zi[:10])
                m.d.sync += st.eq(S.PF1)
            with m.Case(S.PF1):
                # ends: f0 = end(2v), f1 = f2 = end(2v+1); the fill pass turns f0/f1 into starts
                e0_ = (pacc + osr.data[0:OCB])[:OCB]
                e1_ = (e0_ + osr.data[OCB:2 * OCB])[:OCB]
                m.d.comb += [osw.addr.eq(zi[:10]), osw.data.eq(Cat(e0_, e1_, e1_)), osw.en.eq(1)]
                m.d.sync += [pacc.eq(e1_), zi.eq(zi + 1), st.eq(S.PF0)]
                with m.If(zi == NLIT // 2 - 1):
                    m.d.sync += [wa.eq(self.astart), wpass.eq(1), st.eq(S.CW0)]
            # fill: occ[--os[lit]] = clause index
            with m.Case(S.FI):
                it_body(S.FI, to_cw_end)
                with m.If((it_n != 0) & (it_k != 0)):
                    m.d.comb += osr.addr.eq(var(it_lit))
                    m.d.sync += [it_l.eq(it_lit), st.eq(S.FI2)]
            with m.Case(S.FI2):
                p_ = Signal(OCB)
                m.d.comb += p_.eq(Mux(it_l[0], osr.data[OCB:2 * OCB], osr.data[0:OCB]) - 1)
                m.d.comb += [osw.addr.eq(var(it_l)), osw.en.eq(1),
                             osw.data.eq(Mux(it_l[0], Cat(osr.data[0:OCB], p_, osr.data[2 * OCB:]),
                                             Cat(p_, osr.data[OCB:])))]
                m.d.comb += [
                             oc_waddr.eq(p_), oc_wdata.eq(wci), oc_wen.eq(1)]
                it_next()
                m.d.sync += st.eq(S.FI)
            # evaluate: true count / critical var per clause, unsat list, break counts

            def ev_end():
                m.d.comb += [cmw.addr.eq(wci), cmw.data.eq(Cat(ev_tc, ev_crit[:CRB], ev_tc == 0, (wa - self.astart)[0])), cmw.en.eq(1),
                             ulw.addr.eq(ul_n), ulw.data.eq(Cat(wci, (wa - self.astart)[0])), ulw.en.eq(ev_tc == 0)]
                with m.If(ev_tc == 0):
                    m.d.sync += [ul_n.eq(ul_n + 1), nunsat.eq(nunsat + 1)]
                m.d.sync += st.eq(Mux(ev_tc == 1, S.EV3, S.CW_END))
            with m.Case(S.EV):
                it_body(S.EV, ev_end)
                with m.If((it_n != 0) & (it_k != 0)):
                    m.d.comb += svr.addr.eq(var(it_lit))
                    m.d.sync += [it_l.eq(it_lit), st.eq(S.EV2)]
            with m.Case(S.EV2):
                with m.If(svr.data[BRB] != it_l[0]):
                    m.d.sync += [ev_tc.eq(ev_tc + 1), ev_crit.eq(ev_crit ^ var(it_l))]
                it_next()
                m.d.sync += st.eq(S.EV)
            with m.Case(S.EV3):
                m.d.comb += svr.addr.eq(ev_crit)
                m.d.sync += st.eq(S.EV4)
            with m.Case(S.EV4):
                m.d.comb += [svw.addr.eq(ev_crit), svw.data.eq(svr.data + 1), svw.en.eq(1)]
                m.d.sync += st.eq(S.CW_END)

            # --- search: pick a random unsat clause ---
            with m.Case(S.S0):
                with m.If(nunsat == 0):
                    m.d.sync += [zi.eq(1), z_v.eq(0), st.eq(S.OUT)]
                with m.Elif(sl_exp_s & (self.dbg_sls_only == 0)):
                    m.d.sync += [sl_cnt.eq(0), st.eq(S.D_0)]
                with m.Else():
                    # uniform index in [0, ul_n) by rejection sampling with a power-of-2 mask
                    pidx = Signal(SCB + 1)
                    m.d.comb += [pidx.eq(rng[0:SCB + 1] & ul_mask), ulr.addr.eq(pidx)]
                    m.d.sync += rng.eq(rng_next)
                    with m.If(pidx < ul_n):
                        m.d.sync += [p_idx.eq(pidx), st.eq(S.S1)]
            with m.Case(S.S1):
                m.d.comb += cmr.addr.eq(ulr.data[:SCB])
                m.d.sync += [p_ci.eq(ulr.data[:SCB]), p_par.eq(ulr.data[SCB]), st.eq(S.S2)]
            with m.Case(S.S2):
                # v19: the clause's w0 read is issued here (acts as IT0); harmless if stale
                p_addr = self.astart + Cat(p_par, p_ci)
                m.d.comb += ar.addr.eq(p_addr)
                m.d.sync += p_cm.eq(cmr.data)
                with m.If(cmr.data[0:4] != 0):
                    # satisfied: drop it from the list (swap with the last entry)
                    m.d.comb += ulr.addr.eq(ul_n - 1)
                    m.d.sync += st.eq(S.S_RM)
                with m.Else():
                    m.d.sync += [it_a.eq(p_addr), p_sum.eq(0), p_j.eq(0),
                                 pv.eq(0), it_ret.eq(S.PW), st.eq(S.IT1)]
            with m.Case(S.S_RM):
                m.d.comb += [ulw.addr.eq(p_idx), ulw.data.eq(ulr.data), ulw.en.eq(1),
                             cmw.addr.eq(p_ci), cmw.data.eq(Cat(p_cm[0:14], Const(0, 1), p_cm[15])), cmw.en.eq(1)]
                m.d.sync += [ul_n.eq(ul_n - 1), st.eq(S.S0)]
            with m.Case(S.PW):
                # pipelined: B = weight of the literal read last cycle, A = read the next literal
                b_ = svr.data[0:BRB]
                bi_ = Mux(b_ > 15, 15, b_[0:4])
                w_ = Mux(sls_k4, wroml[bi_], wrom[bi_])
                with m.If(pv):
                    m.d.sync += [cand[p_j].eq(var(pl)), wt[p_j].eq(w_), cw[p_j].eq(p_sum + w_), p_sum.eq(p_sum + w_),
                                 p_j.eq(p_j + 1)]
                m.d.comb += svr.addr.eq(var(it_lit))
                m.d.sync += [pv.eq(0), pl.eq(it_lit)]
                with m.If((it_n != 0) & (it_k != 0)):
                    m.d.sync += pv.eq(1)
                    it_next()
                with m.Elif(it_n != 0):
                    m.d.sync += [it_ret.eq(S.PW), st.eq(S.IT_F)]
                with m.Elif(~pv):
                    m.d.sync += st.eq(S.PSEL)
            with m.Case(S.PSEL):
                # r uniform in [0, p_sum) by rejection sampling
                psm = Signal(16)
                m.d.comb += psm.eq(smear(p_sum - 1, 16))
                rr = rng[0:16] & psm
                m.d.sync += rng.eq(rng_next)
                with m.If(rr < p_sum):
                    m.d.sync += [p_r.eq(rr), p_j2.eq(0), st.eq(S.PCH)]
            with m.Case(S.PCH):
                # v19: first j with r < cumulative weight (else the last candidate), in one cycle
                selj = Signal(4)
                m.d.comb += selj.eq(p_j - 1)
                for j_ in reversed(range(15)):
                    with m.If((j_ < p_j - 1) & (p_r < cw[j_])):
                        m.d.comb += selj.eq(j_)
                m.d.sync += [xv.eq(cand[selj]), st.eq(S.X0)]
            # --- flip xv ---
            with m.Case(S.X0):
                m.d.comb += [svr.addr.eq(xv), osr.addr.eq(xv)]
                m.d.sync += st.eq(S.X1)
            with m.Case(S.X1):
                m.d.comb += [svw.addr.eq(xv), svw.data.eq(svr.data ^ (1 << BRB)), svw.en.eq(1)]
                m.d.sync += [xa.eq(~svr.data[BRB]), vo.eq(osr.data[0:OCB]),
                             vmid.eq(osr.data[OCB:2 * OCB]), vend.eq(osr.data[2 * OCB:]),
                             q1.eq(0), q2.eq(0), q3.eq(0), q4.eq(0),
                             lcm_v.eq(0), lsv_v.eq(0), st.eq(S.YA)]
            with m.Case(S.YA):
                # occurrence visits, 1 per cycle: s0 occ read, s1 clause-meta read,
                # s2 meta update (+forward), s3 break read, s4 break write (+forward)
                # s0
                nv1 = vo < vend
                m.d.comb += oc_raddr.eq(vo)
                m.d.sync += [q1.eq(nv1), inc1.eq((vo < vmid) == xa)]
                with m.If(nv1):
                    m.d.sync += vo.eq(vo + 1)
                # s1
                m.d.comb += cmr.addr.eq(oc_rdata)
                m.d.sync += [ci2.eq(oc_rdata), q2.eq(q1), inc2.eq(inc1)]
                # s2
                cmd = Signal(CMW)
                m.d.comb += cmd.eq(Mux(lcm_v & (lcm_ci == ci2), lcm_d, cmr.data))
                tc_ = cmd[0:4]
                cr_ = cmd[4:14]
                fg_ = cmd[14]
                ncr = cr_ ^ xv[:CRB]
                ncm = Signal(CMW)
                m.d.comb += [cmw.addr.eq(ci2), cmw.data.eq(ncm), cmw.en.eq(q2)]
                m.d.sync += [lcm_v.eq(q2), lcm_ci.eq(ci2), lcm_d.eq(ncm), q3.eq(0)]
                with m.If(inc2):
                    m.d.comb += ncm.eq(Cat((tc_ + 1)[:4], ncr, fg_, cmd[15]))
                    with m.If(q2 & (tc_ == 0)):
                        m.d.sync += [nunsat.eq(nunsat - 1), q3.eq(1), u3.eq(xv), d3.eq(1)]
                    with m.Elif(q2 & (tc_ == 1)):
                        m.d.sync += [q3.eq(1), u3.eq(cr_), d3.eq(0)]
                with m.Else():
                    m.d.comb += ncm.eq(Cat((tc_ - 1)[:4], ncr, fg_ | (tc_ == 1), cmd[15]))
                    with m.If(q2 & (tc_ == 1)):
                        m.d.comb += [ulw.addr.eq(ul_n), ulw.data.eq(Cat(ci2, cmd[15])), ulw.en.eq(~fg_)]
                        m.d.sync += [nunsat.eq(nunsat + 1), q3.eq(1), u3.eq(xv), d3.eq(0)]
                        with m.If(~fg_):
                            m.d.sync += ul_n.eq(ul_n + 1)
                    with m.Elif(q2 & (tc_ == 2)):
                        m.d.sync += [q3.eq(1), u3.eq(ncr), d3.eq(1)]
                with m.If(~nv1 & ~q1 & ~q2):
                    m.d.sync += st.eq(S.S0)    # v19: s3/s4 finish in the background (below)
            # --- SLS found a model: copy it into the val memory, then the self-check ---
            with m.Case(S.OUT):
                zav = Signal()
                m.d.comb += [zav.eq(zi <= nvars), svr.addr.eq(zi)]
                m.d.sync += [z_v.eq(zav), z_a.eq(zi)]
                with m.If(zav):
                    m.d.sync += zi.eq(zi + 1)
                za = svr.data[BRB]
                m.d.comb += [vw.addr.eq(z_a), vw.data.eq(Cat(za, 1, za, 0)), vw.en.eq(z_v)]
                with m.If(~zav & ~z_v):
                    m.d.sync += [iq.eq(1), st.eq(S.K_0)]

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
                    m.d.sync += [st.eq(S.F_0B), fc_k.eq(0), fc_ok.eq(0), fc_wi.eq(0), fc_j.eq(0)]
            with m.Case(S.F_0B):
                m.d.comb += ar.addr.eq(fc_a + 1)
                m.d.sync += [fc_short.eq(ar.data[32]), st.eq(S.F_1)]
            with m.Case(S.F_1):
                m.d.sync += [fc_w1.eq(ar.data), fc_len.eq(Mux(fc_short, 3, ar.data[24:33])),
                             st.eq(S.F_2)]
            with m.Case(S.F_2):
                with m.If(fc_k == fc_len):
                    with m.If(fc_ok):
                        m.d.sync += [fc_a.eq(fc_a + Mux(fc_short, 2, nw(fc_len))), st.eq(S.F_0)]
                    with m.Else():
                        m.d.sync += [st.eq(S.GIVEUP), info.eq(INFO_SELFCHECK)]
                with m.Else():
                    m.d.comb += ar.addr.eq(fc_a + 2 + fc_wi)
                    m.d.sync += st.eq(S.F_3)
            with m.Case(S.F_3):
                l_ = Signal(LB)
                with m.If(fc_k == 0):
                    m.d.comb += l_.eq(fc_w1[0:12])
                with m.Elif(fc_k == 1):
                    m.d.comb += l_.eq(fc_w1[12:24])
                with m.Elif(fc_short):
                    m.d.comb += l_.eq(fc_w1[24:36])
                with m.Else():
                    m.d.comb += l_.eq(Mux(fc_j == 0, ar.data[0:12],
                                          Mux(fc_j == 1, ar.data[12:24], ar.data[24:36])))
                    with m.If(fc_j == 2):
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
            with m.Case(S.XWAIT):
                # v20: XOR / Gaussian-elimination pre-phase (xorgauss.py)
                # v21: also the pigeonhole pre-phase (phpcheck.py); UNSAT if either proves it
                with m.If(xg.done & pc.done):
                    pre_unsat = xg.unsat | pc.unsat
                    if self.dbg_xor_only:   # debug only: stop after the pre-phases,
                        # info = 0x100000 | rows | 0x200000 (xor unsat) | 0x400000 (php unsat)
                        m.d.sync += [st.eq(Mux(pre_unsat, S.UNSAT, S.GIVEUP)),
                                     info.eq(Cat(xg.nrows, Const(0, 20 - len(xg.nrows)), Const(1, 1), xg.unsat, pc.unsat))]
                    else:
                        m.d.sync += st.eq(Mux(pre_unsat, S.UNSAT, S.INITQ))
            with m.Case(S.XOVF):
                with m.If(xg.done & pc.done):
                    with m.If(xg.unsat | pc.unsat):
                        m.d.sync += st.eq(S.UNSAT)
                    with m.Else():
                        m.d.sync += [st.eq(S.REJECT), info.eq(INFO_OVERFLOW)]
            with m.Case(S.HALT):
                m.d.comb += vr.addr.eq(self.model_addr[:VB] + 1)

        # ---- v19: SLS visit pipeline stages s3/s4 (break-count read-modify-write), run in any state;
        # q3/q4 are only set by the occurrence walk (YA), the following states (S0/S1) do not use sv ----
        with m.If(q3):
            m.d.comb += svr.addr.eq(u3)
        m.d.sync += [q4.eq(q3), u4.eq(u3), d4.eq(d3)]
        svd = Mux(lsv_v & (lsv_u == u4), lsv_d, svr.data)
        nsv = Signal(BRB + 1)
        m.d.comb += nsv.eq(Mux(d4, svd + 1, svd - 1))
        with m.If(q4):
            m.d.comb += [svw.addr.eq(u4), svw.data.eq(nsv), svw.en.eq(1)]
        m.d.sync += [lsv_v.eq(q4), lsv_u.eq(u4), lsv_d.eq(nsv)]

        # ---- debug only (class attribute dbg_stop_flips > 0, no logic otherwise): after N flips,
        # stop with GIVEUP and info = hash of the flip sequence (variable, new value) ----
        if self.dbg_stop_flips:
            dbg_fc = Signal(32)
            dbg_h = Signal(32)
            with m.If(st == S.X1):
                m.d.sync += [dbg_fc.eq(dbg_fc + 1),
                             dbg_h.eq(Cat(dbg_h[27:], dbg_h[:27]) ^ Cat(xv, ~svr.data[BRB]))]
            with m.If((st == S.S0) & (dbg_fc == self.dbg_stop_flips)):
                m.d.sync += [st.eq(S.GIVEUP), info.eq(dbg_h)]

        with m.If(self.abort & (st != S.CLEAR) & ((st != S.IDLE) | dirty)):
            m.d.sync += [q3.eq(0), q4.eq(0), st.eq(S.CLEAR), clr.eq(0), dirty.eq(0), start_pend.eq(0)]

        return m
