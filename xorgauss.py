"""XOR pre-phase: exact XOR detection on the loaded clauses + GF(2) Gaussian elimination.

Runs after load, before CDCL.  Reports `unsat` only if a set of ORIGINAL clauses is
exactly equivalent to a system of XOR constraints with no solution:

* During load, every clause with 1..7 literals whose variables are all < XV is copied
  into `cbuf` (header word = length, then one word per literal {sign, var}).  Other
  clauses are simply not copied (a subset of the clauses is still implied by the formula).
* XOR detection.  A candidate clause A (k literals) must have no negated literal, or exactly
  one negated literal on its smallest variable (so each XOR group has one candidate).
  Its variables are marked in `posmap` (var -> {valid, position}).  Every buffered clause B of
  the same length is checked: each literal must hit a marked variable at a position not yet
  seen in B (so B has exactly A's k distinct variables), and B's number of negated literals
  must have the same parity as A's.  Its sign pattern (bit i = literal at position i negated)
  is recorded in a 128-bit set.  If 2^(k-1) distinct patterns are present, the clauses exclude
  every assignment of A's variables with that negation parity, i.e. they imply
  XOR(vars) = 1 - parity.  That row is written to the matrix.
* Gaussian elimination over GF(2) (rows of XV bits, bit 0 = right-hand side; variables are
  >= 1 so bit 0 is free).  A row that ends with all variable bits 0 and rhs 1 means 0 = 1.

If anything does not fit (too many variables, rows or buffer words, or the work cap is
reached) the phase stops early and works with what it has, which is still sound,
or reports `done` with unsat = 0.
"""

from amaranth import Array, Cat, Const, Elaboratable, Module, Mux, Signal, signed, unsigned
from amaranth.lib.memory import Memory

XV = 512            # variables 1..XV-1 handled
XVB = 9
XK = 7              # max clause length for XOR detection
CBD = 8192          # clause buffer words
CBB = 13
XR = 256            # max XOR rows
XRB = 8
WPR = XV // 32      # 32-bit words per row (16)
WB = 4
WORK_CAP_BITS = 27  # stop detection after 2^27 cycles (~1.7 s @ 78 MHz)

_XST = """
X_IDLE X_A0 X_A1 X_A2 X_A2B X_A3 X_CHK X_B0 X_B1 X_B2 X_B2B X_B3 X_B4 X_B4B X_B5 X_EVAL X_ROW X_UNM
X_GINIT X_COL X_S0 X_S0B X_S1 X_LP0 X_LP1 X_E0 X_E0B X_E1 X_E2 X_E3 X_NEXTC X_F0 X_F0B X_F1 X_DONE
""".split()
X = type("X", (), {n: i for i, n in enumerate(_XST)})
XSB = 6


class XorGauss(Elaboratable):
    def __init__(self):
        self.clear = Signal()        # solver is clearing (abort / power-up): reset + clear posmap
        self.ld_valid = Signal()     # a load word is accepted by the solver this cycle
        self.ld_data = Signal(signed(32))
        self.go = Signal()           # 1-cycle pulse at START
        self.nvars = Signal(32)
        self.done = Signal()         # level: phase finished (valid until clear)
        self.unsat = Signal()        # level, valid with done
        # debug / test visibility
        self.nrows = Signal(XRB + 1)

    def elaborate(self, platform):
        m = Module()

        cbuf = Memory(shape=unsigned(1 + XVB), depth=CBD, init=[])
        posmap = Memory(shape=unsigned(4), depth=XV, init=[])
        mat = Memory(shape=unsigned(32), depth=XR * WPR, init=[])
        m.submodules.x_cbuf = cbuf
        m.submodules.x_posmap = posmap
        m.submodules.x_mat = mat
        cbr, cbw = cbuf.read_port(), cbuf.write_port()
        pmr, pmw = posmap.read_port(), posmap.write_port()
        mr, mw = mat.read_port(), mat.write_port()

        st = Signal(XSB, init=X.X_IDLE)
        done = Signal()
        unsat = Signal()
        m.d.comb += [self.done.eq(done), self.unsat.eq(unsat)]

        # ---------------- load tap ----------------
        cstart = Signal(CBB + 1)          # start of the clause being loaded (= end of the buffer)
        cl_len = Signal(4)
        cl_ok = Signal(init=1)
        d = self.ld_data
        dneg = d[31]
        dabs = Signal(32)
        m.d.comb += dabs.eq(Mux(dneg, -d, d))
        lit_addr = Signal(CBB + 1)
        m.d.comb += lit_addr.eq(cstart + 1 + cl_len)

        # ---------------- detection state ----------------
        a = Signal(CBB + 1)               # candidate header address
        k = Signal(3)
        ai = Signal(3)
        negc = Signal(3)
        minv = Signal(XVB)
        minneg = Signal()
        a_var = Array(Signal(XVB, name=f"a_var{i}") for i in range(XK))
        b = Signal(CBB + 1)
        bi = Signal(3)
        pat = Signal(XK)
        seen = Signal(XK)
        bneg = Signal()
        cur_var = Signal(XVB)
        cbd = Signal(1 + XVB)            # registered cbuf read data
        pmd = Signal(4)                  # registered posmap read data
        mbit = Signal()                  # registered matrix bit
        cw = Signal(32)                  # registered pivot-cache word
        ubit = Signal()                  # registered used[r]
        cur_sign = Signal()
        bitmap = Signal(1 << XK)
        cnt = Signal(XK + 1)
        nrows = Signal(XRB + 1)
        m.d.comb += self.nrows.eq(nrows)
        w = Signal(WB + 1)
        work = Signal(WORK_CAP_BITS + 1)
        nv = Signal(XVB + 1)

        # ---------------- gauss state ----------------
        col = Signal(XVB + 1)
        r = Signal(XRB + 1)
        p = Signal(XRB)
        used = Signal(XR)
        cache = Array(Signal(32, name=f"pc{i}") for i in range(WPR))
        rowbase = Signal(XRB + WB)
        m.d.comb += rowbase.eq(r[:XRB] << WB)

        # row word for the current candidate (word index w)
        rowword = Signal(32)
        terms = []
        for i in range(XK):
            hit = (i < k) & (a_var[i][5:] == w[:WB])
            terms.append(Mux(hit, Const(1, 32) << a_var[i][:5], 0))
        rhs_bit = Mux(w[:WB] == 0, ~negc[0], 0)
        acc = rhs_bit
        for t in terms:
            acc = acc | t
        m.d.comb += rowword.eq(acc)

        # work counter (detection only)
        with m.If((st >= X.X_A0) & (st <= X.X_UNM)):
            m.d.sync += work.eq(work + 1)

        # posmap clear while the solver clears
        pm_clr = Signal(XVB)

        with m.If(self.clear):
            m.d.sync += [st.eq(X.X_IDLE), done.eq(0), unsat.eq(0), cstart.eq(0), cl_len.eq(0),
                         cl_ok.eq(1), nrows.eq(0), pm_clr.eq(pm_clr + 1)]
            m.d.comb += [pmw.addr.eq(pm_clr), pmw.data.eq(0), pmw.en.eq(1)]
        with m.Else():
            with m.Switch(st):
                with m.Case(X.X_IDLE):
                    with m.If(self.ld_valid & ~done):
                        with m.If(d != 0):
                            with m.If(cl_ok):
                                with m.If((cl_len >= XK) | (dabs >= XV) | (lit_addr >= CBD)):
                                    m.d.sync += cl_ok.eq(0)
                                with m.Else():
                                    m.d.comb += [cbw.addr.eq(lit_addr), cbw.data.eq(Cat(dabs[:XVB], dneg)),
                                                 cbw.en.eq(1)]
                                    m.d.sync += cl_len.eq(cl_len + 1)
                        with m.Else():
                            with m.If(cl_ok & (cl_len != 0)):
                                m.d.comb += [cbw.addr.eq(cstart), cbw.data.eq(cl_len), cbw.en.eq(1)]
                                m.d.sync += cstart.eq(lit_addr)
                            m.d.sync += [cl_len.eq(0), cl_ok.eq(1)]
                    with m.If(self.go):
                        m.d.sync += [a.eq(0), nrows.eq(0), work.eq(0), unsat.eq(0),
                                     nv.eq(self.nvars[:XVB + 1])]
                        with m.If((self.nvars >= XV) | (cstart == 0)):
                            m.d.sync += [done.eq(1), st.eq(X.X_DONE)]
                        with m.Else():
                            m.d.sync += st.eq(X.X_A0)

                # ---- candidate A: read header ----
                with m.Case(X.X_A0):
                    m.d.comb += cbr.addr.eq(a)
                    with m.If((a >= cstart) | work[WORK_CAP_BITS]):
                        m.d.sync += st.eq(X.X_GINIT)
                    with m.Else():
                        m.d.sync += st.eq(X.X_A1)
                with m.Case(X.X_A1):
                    m.d.sync += [k.eq(cbr.data[:3]), ai.eq(0), negc.eq(0), minv.eq(XV - 1), minneg.eq(0),
                                 st.eq(X.X_A2)]
                with m.Case(X.X_A2):
                    m.d.comb += cbr.addr.eq(a + 1 + ai)
                    m.d.sync += st.eq(X.X_A2B)
                with m.Case(X.X_A2B):
                    m.d.sync += [cbd.eq(cbr.data), st.eq(X.X_A3)]
                with m.Case(X.X_A3):
                    v = cbd[:XVB]
                    s = cbd[XVB]
                    m.d.comb += [pmw.addr.eq(v), pmw.data.eq(Cat(ai, Const(1, 1))), pmw.en.eq(1)]
                    m.d.sync += [a_var[ai].eq(v), negc.eq(negc + s), ai.eq(ai + 1)]
                    with m.If(v <= minv):
                        m.d.sync += [minv.eq(v), minneg.eq(s)]
                    with m.If(ai + 1 == k):
                        m.d.sync += st.eq(X.X_CHK)
                    with m.Else():
                        m.d.sync += st.eq(X.X_A2)
                with m.Case(X.X_CHK):
                    with m.If((negc == 0) | ((negc == 1) & minneg)):
                        m.d.sync += [bitmap.eq(0), cnt.eq(0), b.eq(0), st.eq(X.X_B0)]
                    with m.Else():
                        m.d.sync += [ai.eq(0), st.eq(X.X_UNM)]

                # ---- scan clauses B ----
                with m.Case(X.X_B0):
                    m.d.comb += cbr.addr.eq(b)
                    with m.If(b >= cstart):
                        m.d.sync += st.eq(X.X_EVAL)
                    with m.Elif(work[WORK_CAP_BITS]):
                        m.d.sync += [ai.eq(0), st.eq(X.X_UNM)]
                    with m.Else():
                        m.d.sync += st.eq(X.X_B1)
                with m.Case(X.X_B1):
                    kb = cbr.data[:3]
                    with m.If(kb != k):
                        m.d.sync += [b.eq(b + 1 + kb), st.eq(X.X_B0)]
                    with m.Else():
                        m.d.sync += [bi.eq(0), pat.eq(0), seen.eq(0), bneg.eq(0), st.eq(X.X_B2)]
                with m.Case(X.X_B2):
                    m.d.comb += cbr.addr.eq(b + 1 + bi)
                    m.d.sync += st.eq(X.X_B2B)
                with m.Case(X.X_B2B):
                    m.d.sync += [cbd.eq(cbr.data), st.eq(X.X_B3)]
                with m.Case(X.X_B3):
                    m.d.comb += pmr.addr.eq(cbd[:XVB])
                    m.d.sync += [cur_sign.eq(cbd[XVB]), st.eq(X.X_B4)]
                with m.Case(X.X_B4):
                    m.d.sync += [pmd.eq(pmr.data), st.eq(X.X_B4B)]
                with m.Case(X.X_B4B):
                    pv = pmd[3]
                    pp = pmd[:3]
                    with m.If(~pv | seen.bit_select(pp, 1)):
                        m.d.sync += [b.eq(b + 1 + k), st.eq(X.X_B0)]
                    with m.Else():
                        m.d.sync += [seen.eq(seen | (Const(1, XK) << pp)),
                                     pat.eq(pat | (cur_sign << pp)),
                                     bneg.eq(bneg ^ cur_sign), bi.eq(bi + 1)]
                        with m.If(bi + 1 == k):
                            m.d.sync += st.eq(X.X_B5)
                        with m.Else():
                            m.d.sync += st.eq(X.X_B2)
                with m.Case(X.X_B5):
                    with m.If((bneg == negc[0]) & ~bitmap.bit_select(pat, 1)):
                        m.d.sync += [bitmap.eq(bitmap | (Const(1, 1 << XK) << pat)), cnt.eq(cnt + 1)]
                    m.d.sync += [b.eq(b + 1 + k), st.eq(X.X_B0)]
                with m.Case(X.X_EVAL):
                    with m.If((cnt == (Const(1, XK + 1) << (k - 1)[:3])) & (nrows < XR)):
                        m.d.sync += [w.eq(0), st.eq(X.X_ROW)]
                    with m.Else():
                        m.d.sync += [ai.eq(0), st.eq(X.X_UNM)]
                with m.Case(X.X_ROW):
                    m.d.comb += [mw.addr.eq(Cat(w[:WB], nrows[:XRB])), mw.data.eq(rowword), mw.en.eq(1)]
                    m.d.sync += w.eq(w + 1)
                    with m.If(w == WPR - 1):
                        m.d.sync += [nrows.eq(nrows + 1), ai.eq(0), st.eq(X.X_UNM)]
                with m.Case(X.X_UNM):
                    m.d.comb += [pmw.addr.eq(a_var[ai]), pmw.data.eq(0), pmw.en.eq(1)]
                    m.d.sync += ai.eq(ai + 1)
                    with m.If(ai + 1 == k):
                        m.d.sync += [a.eq(a + 1 + k), st.eq(X.X_A0)]

                # ---------------- Gaussian elimination ----------------
                with m.Case(X.X_GINIT):
                    m.d.sync += [used.eq(0), col.eq(1)]
                    with m.If(nrows == 0):
                        m.d.sync += [done.eq(1), st.eq(X.X_DONE)]
                    with m.Else():
                        m.d.sync += st.eq(X.X_COL)
                with m.Case(X.X_COL):
                    with m.If(col == XV):   # all columns, regardless of nvars
                        m.d.sync += [r.eq(0), st.eq(X.X_F0)]
                    with m.Else():
                        m.d.sync += [r.eq(0), st.eq(X.X_S0)]
                # find pivot: first unused row with bit col set
                with m.Case(X.X_S0):
                    m.d.comb += mr.addr.eq(rowbase | col[5:])
                    m.d.sync += ubit.eq(used.bit_select(r[:XRB], 1))
                    with m.If(r >= nrows):
                        m.d.sync += st.eq(X.X_NEXTC)
                    with m.Else():
                        m.d.sync += st.eq(X.X_S0B)
                with m.Case(X.X_S0B):
                    m.d.sync += [mbit.eq(mr.data.bit_select(col[:5], 1)), st.eq(X.X_S1)]
                with m.Case(X.X_S1):
                    with m.If(mbit & ~ubit):
                        m.d.sync += [p.eq(r[:XRB]), w.eq(0), st.eq(X.X_LP0)]
                    with m.Else():
                        m.d.sync += [r.eq(r + 1), st.eq(X.X_S0)]
                # load pivot row into cache
                with m.Case(X.X_LP0):
                    m.d.comb += mr.addr.eq(Cat(w[:WB], p))
                    m.d.sync += st.eq(X.X_LP1)
                with m.Case(X.X_LP1):
                    m.d.sync += [cache[w[:WB]].eq(mr.data), w.eq(w + 1)]
                    with m.If(w == WPR - 1):
                        m.d.sync += [used.bit_select(p, 1).eq(1), r.eq(p + 1), st.eq(X.X_E0)]
                    with m.Else():
                        m.d.sync += st.eq(X.X_LP0)
                # eliminate col from every later unused row
                with m.Case(X.X_E0):
                    m.d.comb += mr.addr.eq(rowbase | col[5:])
                    m.d.sync += ubit.eq(used.bit_select(r[:XRB], 1))
                    with m.If(r >= nrows):
                        m.d.sync += st.eq(X.X_NEXTC)
                    with m.Else():
                        m.d.sync += st.eq(X.X_E0B)
                with m.Case(X.X_E0B):
                    m.d.sync += [mbit.eq(mr.data.bit_select(col[:5], 1)), st.eq(X.X_E1)]
                with m.Case(X.X_E1):
                    with m.If(mbit & ~ubit):
                        m.d.sync += [w.eq(0), st.eq(X.X_E2)]
                    with m.Else():
                        m.d.sync += [r.eq(r + 1), st.eq(X.X_E0)]
                with m.Case(X.X_E2):
                    m.d.comb += mr.addr.eq(rowbase | w[:WB])
                    m.d.sync += [cw.eq(cache[w[:WB]]), st.eq(X.X_E3)]
                with m.Case(X.X_E3):
                    m.d.comb += [mw.addr.eq(rowbase | w[:WB]), mw.data.eq(mr.data ^ cw),
                                 mw.en.eq(1)]
                    m.d.sync += w.eq(w + 1)
                    with m.If(w == WPR - 1):
                        m.d.sync += [r.eq(r + 1), st.eq(X.X_E0)]
                    with m.Else():
                        m.d.sync += st.eq(X.X_E2)
                with m.Case(X.X_NEXTC):
                    m.d.sync += [col.eq(col + 1), st.eq(X.X_COL)]
                # final check: an unused row with rhs 1 is 0 = 1
                with m.Case(X.X_F0):
                    m.d.comb += mr.addr.eq(rowbase)
                    m.d.sync += ubit.eq(used.bit_select(r[:XRB], 1))
                    with m.If(r >= nrows):
                        m.d.sync += [done.eq(1), st.eq(X.X_DONE)]
                    with m.Else():
                        m.d.sync += st.eq(X.X_F0B)
                with m.Case(X.X_F0B):
                    m.d.sync += [mbit.eq(mr.data[0]), st.eq(X.X_F1)]
                with m.Case(X.X_F1):
                    with m.If(mbit & ~ubit):
                        m.d.sync += [unsat.eq(1), done.eq(1), st.eq(X.X_DONE)]
                    with m.Else():
                        m.d.sync += [r.eq(r + 1), st.eq(X.X_F0)]
                with m.Case(X.X_DONE):
                    pass
        return m
