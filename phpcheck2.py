"""Pigeonhole pre-phase (rule P) + exactly-one parity (rule E): sound UNSAT tests.

Rule E (v22e, run only if rule P does not fire): a pigeon is exactly-one (EO) if for every
position pair p < q the variables differ and the bit (u_p, u_q) is set (so its clause plus
binaries force exactly one true literal, i.e. XOR(vars) = 1).  Summing the XOR rows of all EO
pigeons: if every variable occurs an even number of times and the number of EO pigeons is
odd, this gives 0 = 1 -> UNSAT.  The per-variable parity is kept on the matrix diagonal
(x, x), which no binary sets and rule P never reads (a == b kills a pair first).

Rule P: a sound UNSAT test for pigeonhole / graph-colouring CNFs.

Fed only by the solver's load tap (the original clauses, in load order).  Reports `unsat`
only with an exact certificate:

* Pigeons: all-positive clauses with 3..PK literals (a repeated variable is harmless: the
  pigeon still needs a true literal at some position, and no (x, x) bit exists), all variables
  1..PV-1, and the same length kk as the first such clause (later ones of another length
  are ignored).  At most PN pigeons are kept (later ones ignored).  Position p = literal
  index in load order.  Pigeon literals are stored in `pg` (pigeon*PK + position).
* Binaries: every clause (-a v -b) with a != b, both < PV, sets the exact bit
  (min(a,b), max(a,b)) in the bit matrix `mt` (352 x 352 bits, 32-bit words).
  Bits, not counts: duplicate clauses cannot fake anything.  a == b never sets a bit.
* Class partitions of the kk positions: S1 = single positions, S2 = pairs {p, p^1}
  (a last odd position stays alone).  Pigeons u, v conflict under a partition if for
  every class c and positions p, q in c the bit (u_p, v_q) is set.
* A greedy clique (repeatedly take the remaining candidate with the most neighbours among
  the remaining candidates; ties -> lowest index) is a set of pairwise-conflicting pigeons.
  If its size exceeds the number of classes, the formula is UNSAT: each pigeon needs a
  true literal in some class, and a class can hold true literals of only one pigeon
  (any two of its literals from different pigeons are excluded by a binary clause).
  A variable shared by two pigeons only removes bits (no (x, x) bit exists), so it can
  only make the test fail, never fire wrongly.
"""

from amaranth import Array, Cat, Const, Elaboratable, Module, Mux, Signal, signed, unsigned
from amaranth.lib.memory import Memory

PV = 352            # variables 1..PV-1
PVB = 9
WPRW = 11           # 32-bit words per matrix row (352 / 32)
MTD = 4096          # matrix words (352 * 11 = 3872 used); cleared in 4096 cycles
PN = 32             # max pigeons
PNB = 5
PK = 32             # max pigeon clause length
PKB = 5

_PST = """
P_IDLE P_U0 P_V0 P_L0 P_L1 P_L2 P_L3 P_L4 P_L5 P_L6 P_NEXT P_C0 P_C1 P_C2 P_C3 P_DONE
E_U0 E_P0 E_P1 E_P2 E_P3 E_P4 E_P5 E_T0 E_T1 E_T2 E_T3 E_T4 E_S0 E_S1 E_S2
""".split()
P = type("P", (), {n: i for i, n in enumerate(_PST)})
PSB = 5


def _popcount(x, n):
    terms = [x[i] for i in range(n)]
    while len(terms) > 1:
        nxt = [terms[i] + terms[i + 1] for i in range(0, len(terms) - 1, 2)]
        if len(terms) & 1:
            nxt.append(terms[-1])
        terms = nxt
    return terms[0]


class PhpCheck(Elaboratable):
    def __init__(self):
        self.clear = Signal()
        self.ld_valid = Signal()
        self.ld_data = Signal(signed(32))
        self.go = Signal()
        self.nvars = Signal(32)
        self.done = Signal()
        self.unsat = Signal()
        # debug / test visibility
        self.npig = Signal(PNB + 1)
        self.kk = Signal(PKB + 1)
        self.clq1 = Signal(PNB + 1)
        self.clq2 = Signal(PNB + 1)
        self.neo = Signal(PNB + 1)       # rule E: number of exactly-one pigeons

    def elaborate(self, platform):
        m = Module()
        mt = Memory(shape=unsigned(32), depth=MTD, init=[])
        pg = Memory(shape=unsigned(PVB), depth=PN * PK, init=[])
        m.submodules.p_mt = mt
        m.submodules.p_pg = pg
        am = Memory(shape=unsigned(2 * PN), depth=PN, init=[])    # adjacency rows {S2, S1}
        m.submodules.p_am = am
        mr, mw = mt.read_port(), mt.write_port()
        pr, pw = pg.read_port(), pg.write_port()
        amr, amw = am.read_port(), am.write_port()
        m.d.comb += [mw.en.eq(0), pw.en.eq(0), amw.en.eq(0)]

        st = Signal(PSB, init=P.P_IDLE)
        done = Signal()
        unsat = Signal()
        m.d.comb += [self.done.eq(done), self.unsat.eq(unsat)]

        def mword(a, b):
            # word index of bit (a, b), a < b: a * 11 + b // 32
            return (a << 3) + (a << 1) + a + (b >> 5)

        # ---------------- load tap, registered twice (timing) ----------------
        # stage A: raw word; stage B: {var, negative, in range, zero}; the clause logic uses stage B.
        va = Signal()
        da = Signal(signed(32))
        vb = Signal()
        bneg = Signal()
        bzero = Signal()
        binr = Signal()
        bvar = Signal(PVB)
        go_a = Signal()
        go_b = Signal()
        m.d.sync += [va.eq(self.ld_valid & ~self.clear), da.eq(self.ld_data),
                     go_a.eq(self.go & ~self.clear), go_b.eq(go_a & ~self.clear)]
        aabs = Signal(32)
        m.d.comb += aabs.eq(Mux(da[31], -da, da))
        m.d.sync += [vb.eq(va & ~self.clear), bneg.eq(da[31]), bzero.eq(da == 0),
                     binr.eq((aabs != 0) & (aabs < PV)), bvar.eq(aabs[:PVB])]
        bin_w = Signal(12)              # matrix word / bit of the current clause's first two literals
        bin_b = Signal(5)
        cl_len = Signal(7)
        cl_ok = Signal(init=1)          # still a pigeon candidate
        neg_ok = Signal(init=1)         # all literals negative and < PV
        lit0 = Signal(PVB)              # first two literals (for binaries)
        lit1 = Signal(PVB)
        npig = Signal(PNB + 1)
        kk = Signal(PKB + 1)
        m.d.comb += [self.npig.eq(npig), self.kk.eq(kk)]
        # pending matrix bit set (read-modify-write)
        sb_v = Signal()
        sb_w = Signal(12)
        sb_b = Signal(5)
        clr_i = Signal(12)

        # ---------------- check state ----------------
        u = Signal(PNB + 1)
        v = Signal(PNB + 1)
        pp = Signal(PKB + 1)
        ra = Signal(PVB)
        rb1 = Signal(PVB)
        rb2 = Signal(PVB)
        ok1 = Signal()
        ok2 = Signal()
        maddr = Signal(12)
        mbit = Signal(5)
        mbit2 = Signal(5)
        acc1 = Signal(PN)               # adjacency row of pigeon u being built (S1, S2)
        acc2 = Signal(PN)
        part = Signal()                 # 0: S1, 1: S2
        cand = Signal(PN)
        csz = Signal(PNB + 1)
        w = Signal(PNB + 1)
        best = Signal(PNB + 1)
        bestc = Signal(7)
        clq1 = Signal(PNB + 1)
        clq2 = Signal(PNB + 1)
        m.d.comb += [self.clq1.eq(clq1), self.clq2.eq(clq2)]
        # rule E
        eo = Signal(PN)
        neo = Signal(PNB + 1)
        eo_ok = Signal()
        qq = Signal(PKB + 1)
        ex = Signal(PVB + 1)
        efound = Signal()
        m.d.comb += self.neo.eq(neo)
        x1 = Signal(PN)
        c0 = Signal()
        w0 = Signal(PNB + 1)
        q0 = Signal()
        c1 = Signal()
        w1 = Signal(PNB + 1)
        q1 = Signal()
        partner = Signal(PKB + 1)
        m.d.comb += partner.eq(Mux((pp ^ 1) < kk, pp ^ 1, pp))

        with m.If(self.clear):
            m.d.sync += [st.eq(P.P_IDLE), done.eq(0), unsat.eq(0), cl_len.eq(0), cl_ok.eq(1),
                         neg_ok.eq(1), npig.eq(0), kk.eq(0), sb_v.eq(0), clr_i.eq(clr_i + 1),
                         clq1.eq(0), clq2.eq(0)]
            m.d.comb += [mw.addr.eq(clr_i), mw.data.eq(0), mw.en.eq(1)]
        with m.Else():
            m.d.sync += clr_i.eq(0)
            # matrix bit set, second half (data read last cycle)
            with m.If(sb_v):
                m.d.comb += [mw.addr.eq(sb_w), mw.data.eq(mr.data | (Const(1, 32) << sb_b)), mw.en.eq(1)]
                m.d.sync += sb_v.eq(0)
            with m.Switch(st):
                with m.Case(P.P_IDLE):
                    with m.If(vb & ~done):
                        with m.If(~bzero):
                            with m.If(~(~bneg & binr & (cl_len < PK) & (npig < PN))):
                                m.d.sync += cl_ok.eq(0)
                            with m.If(~(bneg & binr)):
                                m.d.sync += neg_ok.eq(0)
                            with m.If(cl_len == 0):
                                m.d.sync += lit0.eq(bvar)
                            with m.If(cl_len == 1):
                                m.d.sync += lit1.eq(bvar)
                            with m.If(cl_len < PK):
                                with m.If(npig < PN):
                                    m.d.comb += [pw.addr.eq(Cat(cl_len[:PKB], npig[:PNB])),
                                                 pw.data.eq(bvar), pw.en.eq(1)]
                            with m.If(cl_len == 1):
                                # matrix word/bit for (lits[0], this literal), used if the clause is a binary
                                lo = Mux(lit0 < bvar, lit0, bvar)
                                hi = Mux(lit0 < bvar, bvar, lit0)
                                m.d.sync += [bin_w.eq(mword(lo, hi)), bin_b.eq(hi[:5])]
                            with m.If(cl_len != 127):
                                m.d.sync += cl_len.eq(cl_len + 1)
                        with m.Else():
                            # clause end
                            with m.If((cl_len == 2) & neg_ok & (lit0 != lit1)):
                                m.d.comb += mr.addr.eq(bin_w)
                                m.d.sync += [sb_v.eq(1), sb_w.eq(bin_w), sb_b.eq(bin_b)]
                            with m.If(cl_ok & (cl_len >= 3) & (cl_len <= PK) & ((kk == 0) | (cl_len == kk))):
                                m.d.sync += npig.eq(npig + 1)
                                with m.If(kk == 0):
                                    m.d.sync += kk.eq(cl_len)
                            m.d.sync += [cl_len.eq(0), cl_ok.eq(1), neg_ok.eq(1)]
                    with m.If(go_b):
                        m.d.sync += [unsat.eq(0), u.eq(0), clq1.eq(0), clq2.eq(0), eo.eq(0), neo.eq(0)]
                        with m.If((npig < 2) | (kk < 3)):
                            m.d.sync += [done.eq(1), st.eq(P.P_DONE)]
                        with m.Else():
                            m.d.sync += st.eq(P.P_U0)

                # ---- adjacency: row u = conflicts of u with every v != u (symmetric relation) ----
                with m.Case(P.P_U0):
                    with m.If(u >= npig):
                        m.d.sync += [part.eq(0), st.eq(P.P_C0)]
                    with m.Else():
                        m.d.sync += [v.eq(0), acc1.eq(0), acc2.eq(0), st.eq(P.P_V0)]
                with m.Case(P.P_V0):
                    with m.If(v >= npig):
                        m.d.comb += [amw.addr.eq(u[:PNB]), amw.data.eq(Cat(acc1, acc2)), amw.en.eq(1)]
                        m.d.sync += [u.eq(u + 1), st.eq(P.P_U0)]
                    with m.Elif(v == u):
                        m.d.sync += v.eq(v + 1)
                    with m.Else():
                        m.d.sync += [pp.eq(0), ok1.eq(1), ok2.eq(1), st.eq(P.P_L0)]
                with m.Case(P.P_L0):
                    with m.If((pp >= kk) | ~(ok1 | ok2)):
                        vbit = Const(1, PN) << v[:PNB]
                        with m.If(ok1):
                            m.d.sync += acc1.eq(acc1 | vbit)
                        with m.If(ok2):
                            m.d.sync += acc2.eq(acc2 | vbit)
                        m.d.sync += [v.eq(v + 1), st.eq(P.P_V0)]
                    with m.Else():
                        m.d.comb += pr.addr.eq(Cat(pp[:PKB], u[:PNB]))
                        m.d.sync += st.eq(P.P_L1)
                with m.Case(P.P_L1):
                    m.d.comb += pr.addr.eq(Cat(pp[:PKB], v[:PNB]))
                    m.d.sync += [ra.eq(pr.data), st.eq(P.P_L2)]
                with m.Case(P.P_L2):
                    m.d.comb += pr.addr.eq(Cat(partner[:PKB], v[:PNB]))
                    m.d.sync += [rb1.eq(pr.data), st.eq(P.P_L3)]
                with m.Case(P.P_L3):
                    # address of bit (ra, rb1)
                    lo = Mux(ra < rb1, ra, rb1)
                    hi = Mux(ra < rb1, rb1, ra)
                    m.d.sync += [rb2.eq(pr.data), maddr.eq(mword(lo, hi)), mbit.eq(hi[:5]), st.eq(P.P_L4)]
                    with m.If(ra == rb1):
                        m.d.sync += [ok1.eq(0), ok2.eq(0)]
                with m.Case(P.P_L4):
                    m.d.comb += mr.addr.eq(maddr)
                    lo = Mux(ra < rb2, ra, rb2)
                    hi = Mux(ra < rb2, rb2, ra)
                    m.d.sync += [maddr.eq(mword(lo, hi)), mbit2.eq(hi[:5]), st.eq(P.P_L5)]
                    with m.If(ra == rb2):
                        m.d.sync += ok2.eq(0)
                with m.Case(P.P_L5):
                    m.d.comb += mr.addr.eq(maddr)
                    with m.If(~mr.data.bit_select(mbit, 1)):
                        m.d.sync += [ok1.eq(0), ok2.eq(0)]
                    m.d.sync += st.eq(P.P_L6)
                with m.Case(P.P_L6):
                    with m.If(~mr.data.bit_select(mbit2, 1)):
                        m.d.sync += ok2.eq(0)
                    m.d.sync += [pp.eq(pp + 1), st.eq(P.P_L0)]

                # ---- greedy clique for partition `part` ----
                with m.Case(P.P_C0):
                    m.d.sync += [cand.eq(Mux(npig >= PN, Const((1 << PN) - 1, PN),
                                             (Const(1, PN + 1) << npig) - 1)),
                                 csz.eq(0), st.eq(P.P_C1), w.eq(0), best.eq(PN), bestc.eq(0), q0.eq(0), q1.eq(0)]
                with m.Case(P.P_C1):
                    # scan candidates w = 0..npig-1, keep the one with the most neighbours in cand
                    # (3-stage pipeline: s0 reads row w, s1 registers row & cand, s2 counts and compares)
                    m.d.comb += amr.addr.eq(w[:PNB])
                    m.d.sync += [c0.eq(cand.bit_select(w[:PNB], 1) & (w < npig)), w0.eq(w), q0.eq(w < npig)]
                    with m.If(w < npig):
                        m.d.sync += w.eq(w + 1)
                    rowsel = Mux(part, amr.data[PN:], amr.data[:PN])
                    m.d.sync += [x1.eq(rowsel & cand), c1.eq(c0), w1.eq(w0), q1.eq(q0)]
                    cnt = _popcount(x1, PN)
                    with m.If(q1 & c1 & ((best == PN) | (cnt > bestc))):
                        m.d.sync += [best.eq(w1), bestc.eq(cnt)]
                    with m.If((w >= npig) & ~q0 & ~q1):
                        m.d.sync += st.eq(P.P_C2)
                with m.Case(P.P_C2):
                    with m.If(best == PN):
                        # clique complete
                        ncls = Mux(part, (kk + 1) >> 1, kk)
                        with m.If(part):
                            m.d.sync += clq2.eq(csz)
                        with m.Else():
                            m.d.sync += clq1.eq(csz)
                        with m.If(csz > ncls):
                            m.d.sync += unsat.eq(1)
                        with m.If(csz > ncls):
                            m.d.sync += [done.eq(1), st.eq(P.P_DONE)]
                        with m.Elif(part):
                            m.d.sync += [u.eq(0), st.eq(P.E_U0)]     # rule P failed: try rule E
                        with m.Else():
                            m.d.sync += [part.eq(1), st.eq(P.P_C0)]
                    with m.Else():
                        m.d.comb += amr.addr.eq(best[:PNB])
                        m.d.sync += st.eq(P.P_C3)
                with m.Case(P.P_C3):
                    adjb = Mux(part, amr.data[PN:], amr.data[:PN])
                    m.d.sync += [csz.eq(csz + 1), cand.eq(cand & adjb), w.eq(0), best.eq(PN),
                                 bestc.eq(0), q0.eq(0), q1.eq(0), st.eq(P.P_C1)]
                with m.Case(P.P_DONE):
                    pass

                # ---- rule E (exactly-one parity) ----
                # E1: pigeon u is EO if every position pair p < q has distinct vars and bit (u_p, u_q)
                with m.Case(P.E_U0):
                    with m.If(u >= npig):
                        m.d.sync += [u.eq(0), st.eq(P.E_T0)]
                    with m.Else():
                        m.d.sync += [pp.eq(0), qq.eq(1), eo_ok.eq(1), st.eq(P.E_P0)]
                with m.Case(P.E_P0):
                    with m.If((pp >= kk - 1) | ~eo_ok):
                        with m.If(eo_ok):
                            m.d.sync += [eo.eq(eo | (Const(1, PN) << u[:PNB])), neo.eq(neo + 1)]
                        m.d.sync += [u.eq(u + 1), st.eq(P.E_U0)]
                    with m.Else():
                        m.d.comb += pr.addr.eq(Cat(pp[:PKB], u[:PNB]))
                        m.d.sync += st.eq(P.E_P1)
                with m.Case(P.E_P1):
                    m.d.comb += pr.addr.eq(Cat(qq[:PKB], u[:PNB]))
                    m.d.sync += [ra.eq(pr.data), st.eq(P.E_P2)]
                with m.Case(P.E_P2):
                    m.d.sync += [rb1.eq(pr.data), st.eq(P.E_P3)]
                with m.Case(P.E_P3):
                    lo = Mux(ra < rb1, ra, rb1)
                    hi = Mux(ra < rb1, rb1, ra)
                    m.d.sync += [maddr.eq(mword(lo, hi)), mbit.eq(hi[:5]), st.eq(P.E_P4)]
                    with m.If(ra == rb1):
                        m.d.sync += eo_ok.eq(0)
                with m.Case(P.E_P4):
                    m.d.comb += mr.addr.eq(maddr)
                    m.d.sync += st.eq(P.E_P5)
                with m.Case(P.E_P5):
                    with m.If(~mr.data.bit_select(mbit, 1)):
                        m.d.sync += eo_ok.eq(0)
                    with m.If(qq + 1 >= kk):
                        m.d.sync += [pp.eq(pp + 1), qq.eq(pp + 2)]
                    with m.Else():
                        m.d.sync += qq.eq(qq + 1)
                    m.d.sync += st.eq(P.E_P0)
                # E2: toggle the diagonal bit (x, x) (never set by a binary, never read by rule P)
                # for every variable of every EO pigeon -> per-variable parity
                with m.Case(P.E_T0):
                    with m.If(u >= npig):
                        m.d.sync += [ex.eq(1), efound.eq(0), st.eq(P.E_S0)]
                    with m.Elif(~eo.bit_select(u[:PNB], 1)):
                        m.d.sync += u.eq(u + 1)
                    with m.Else():
                        m.d.sync += [pp.eq(0), st.eq(P.E_T1)]
                with m.Case(P.E_T1):
                    with m.If(pp >= kk):
                        m.d.sync += [u.eq(u + 1), st.eq(P.E_T0)]
                    with m.Else():
                        m.d.comb += pr.addr.eq(Cat(pp[:PKB], u[:PNB]))
                        m.d.sync += st.eq(P.E_T2)
                with m.Case(P.E_T2):
                    m.d.sync += [maddr.eq(mword(pr.data, pr.data)), mbit.eq(pr.data[:5]), st.eq(P.E_T3)]
                with m.Case(P.E_T3):
                    m.d.comb += mr.addr.eq(maddr)
                    m.d.sync += st.eq(P.E_T4)
                with m.Case(P.E_T4):
                    m.d.comb += [mw.addr.eq(maddr), mw.data.eq(mr.data ^ (Const(1, 32) << mbit)), mw.en.eq(1)]
                    m.d.sync += [pp.eq(pp + 1), st.eq(P.E_T1)]
                # E3: all parities even and an odd number of EO pigeons -> sum of the XOR rows is 0 = 1
                with m.Case(P.E_S0):
                    with m.If(ex >= PV):
                        with m.If(~efound & neo[0]):
                            m.d.sync += unsat.eq(1)
                        m.d.sync += [done.eq(1), st.eq(P.P_DONE)]
                    with m.Else():
                        m.d.sync += [maddr.eq(mword(ex[:PVB], ex[:PVB])), mbit.eq(ex[:5]), st.eq(P.E_S1)]
                with m.Case(P.E_S1):
                    m.d.comb += mr.addr.eq(maddr)
                    m.d.sync += st.eq(P.E_S2)
                with m.Case(P.E_S2):
                    with m.If(mr.data.bit_select(mbit, 1)):
                        m.d.sync += efound.eq(1)
                    m.d.sync += [ex.eq(ex + 1), st.eq(P.E_S0)]
        return m


def reference(cls, nv=None):
    """Python model of exactly the hardware rules; returns (unsat, npig, kk, clq1, clq2)"""
    bits = set()
    pigs = []
    kk = 0
    for c in cls:
        if len(c) == 2 and c[0] < 0 and c[1] < 0 and -c[0] < PV and -c[1] < PV and c[0] != c[1]:
            a, b = -c[0], -c[1]
            bits.add((min(a, b), max(a, b)))
        if 3 <= len(c) <= PK and all(0 < x < PV for x in c) \
                and len(pigs) < PN and (kk == 0 or len(c) == kk):
            pigs.append(list(c))
            if kk == 0:
                kk = len(c)
    n = len(pigs)
    if n < 2 or kk < 3:
        return False, n, kk, 0, 0, 0
    bit = lambda a, b: a != b and (min(a, b), max(a, b)) in bits
    partner = lambda p: p ^ 1 if (p ^ 1) < kk else p
    adj = [[set() for _ in range(n)] for _ in range(2)]
    for u in range(n):
        for v in range(u + 1, n):
            o1 = all(bit(pigs[u][p], pigs[v][p]) for p in range(kk))
            o2 = o1 and all(bit(pigs[u][p], pigs[v][partner(p)]) for p in range(kk))
            if o1: adj[0][u].add(v); adj[0][v].add(u)
            if o2: adj[1][u].add(v); adj[1][v].add(u)
    def rule_e():
        # exactly-one pigeons: every position pair has distinct vars and a binary
        eo = [pg for pg in pigs if all(bit(pg[p], pg[q]) for p in range(kk) for q in range(p + 1, kk))]
        par = {}
        for pg in eo:
            for x in pg:
                par[x] = par.get(x, 0) ^ 1
        return len(eo) % 2 == 1 and not any(par.values()), len(eo)
    res = []
    for part in (0, 1):
        cand = set(range(n)); sz = 0
        while cand:
            best = None; bc = -1
            for w in range(n):
                if w in cand:
                    c = len(adj[part][w] & cand)
                    if best is None or c > bc:
                        best, bc = w, c
            sz += 1; cand &= adj[part][best]
        res.append(sz)
        ncls = (kk + 1) // 2 if part else kk
        if sz > ncls:
            return True, n, kk, res[0], (res[1] if part else 0), 0
    e, neo = rule_e()
    return e, n, kk, res[0], res[1], neo
