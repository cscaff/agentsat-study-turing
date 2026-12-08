"""Amaranth-sim test of xorgauss.XorGauss alone against a Python reference (tools/xor_analyze.py logic).
Run: ~/venv/bin/python tests/test_xorgauss.py [n_random]"""
import random, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from amaranth.sim import Simulator
from xorgauss import XorGauss, XV, XK, CBD

def ref(cls, nv):
    """reference: same rules as the hardware (buffer limits included)"""
    if nv >= XV: return False, 0
    buf = []; used = 1
    for c in cls:
        if 1 <= len(c) <= XK and all(abs(x) < XV for x in c) and used + 1 + len(c) <= CBD:
            buf.append(c); used += 1 + len(c)
        # hardware: a clause that does not fit is skipped; later shorter ones may still fit
    rows = []
    for A in buf:
        k = len(A); negc = sum(1 for x in A if x < 0)
        mv = min(abs(x) for x in A); mneg = [x for x in A if abs(x) == mv][-1] < 0
        if not (negc == 0 or (negc == 1 and mneg)): continue
        pos = {}
        for i, x in enumerate(A): pos[abs(x)] = i
        pats = set()
        for B in buf:
            if len(B) != k: continue
            seen = 0; pat = 0; ok = True; bn = 0
            for x in B:
                if abs(x) not in pos or (seen >> pos[abs(x)]) & 1: ok = False; break
                seen |= 1 << pos[abs(x)]
                if x < 0: pat |= 1 << pos[abs(x)]; bn ^= 1
            if ok and bn == (negc & 1): pats.add(pat)
        if len(pats) == 1 << (k - 1) and len(rows) < 256:
            rows.append((set(abs(x) for x in A), 1 - (negc & 1)))
    piv = {}
    for vs, rhs in rows:
        mm = 0
        for v in vs: mm ^= 1 << v
        while mm:
            p = mm.bit_length() - 1
            if p in piv: pm, pr = piv[p]; mm ^= pm; rhs ^= pr
            else: piv[p] = (mm, rhs); break
        else:
            if rhs: return True, len(rows)
    return False, len(rows)

def run_hw(cls, nv, max_cycles=3_000_000):
    dut = XorGauss()
    out = {}
    async def tb(ctx):
        ctx.set(dut.clear, 1)
        for _ in range(520): await ctx.tick()
        ctx.set(dut.clear, 0)
        ctx.set(dut.nvars, nv)
        for c in cls:
            for x in list(c) + [0]:
                ctx.set(dut.ld_valid, 1); ctx.set(dut.ld_data, x)
                await ctx.tick()
                ctx.set(dut.ld_valid, 0)
                await ctx.tick()   # gap like the real solver (LD_* states)
        ctx.set(dut.go, 1); await ctx.tick(); ctx.set(dut.go, 0)
        n = 0
        while not ctx.get(dut.done) and n < max_cycles:
            await ctx.tick(); n += 1
        out['done'] = ctx.get(dut.done); out['unsat'] = ctx.get(dut.unsat); out['rows'] = ctx.get(dut.nrows); out['cyc'] = n
    sim = Simulator(dut); sim.add_clock(1e-8); sim.add_testbench(tb)
    sim.run()
    return out

def xor_cnf(vs, rhs):
    k = len(vs); out = []
    for mask in range(1 << k):
        if bin(mask).count('1') & 1 == (1 - rhs):   # excluded assignments: parity != rhs ... clause negates var where mask bit set
            out.append([(-v if (mask >> i) & 1 else v) for i, v in enumerate(vs)])
    return out

def gen(rng):
    nv = rng.choice([5, 8, 12, 20, 40])
    cls = []
    nx = rng.randint(1, nv + 3)
    for _ in range(nx):
        k = rng.randint(1, min(5, nv))
        vs = rng.sample(range(1, nv + 1), k)
        cl = xor_cnf(vs, rng.randint(0, 1))
        mode = rng.random()
        if mode < 0.15 and len(cl) > 1: cl.pop(rng.randrange(len(cl)))          # incomplete group
        elif mode < 0.25 and len(cl) > 1: cl[rng.randrange(len(cl))] = list(cl[0])  # duplicate instead of one
        cls += cl
    for _ in range(rng.randint(0, 6)):   # noise
        k = rng.randint(1, 4); c = [rng.choice([-1, 1]) * rng.randint(1, nv) for _ in range(k)]
        cls.append(c)
    for c in cls: rng.shuffle(c)
    rng.shuffle(cls)
    return nv, cls

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    from pysat.solvers import Minisat22
    rng = random.Random(7); bad = 0; nun = 0
    for t in range(n):
        nv, cls = gen(rng)
        hw = run_hw(cls, nv)
        exp, nr = ref(cls, nv)
        s = Minisat22(bootstrap_with=cls); truth_sat = s.solve(); s.delete()
        flag = ''
        if not hw['done']: flag = 'NOT DONE'
        elif hw['unsat'] and truth_sat: flag = '!!! WRONG UNSAT'
        elif bool(hw['unsat']) != exp or hw['rows'] != nr: flag = 'mismatch vs ref'
        if flag: bad += 1
        nun += hw['unsat']
        print(t, 'nv', nv, 'ncl', len(cls), 'hw', hw, 'ref', (exp, nr), 'truth', 'SAT' if truth_sat else 'UNSAT', flag, flush=True)
    print('bad', bad, 'hw-unsat', nun, 'of', n)
