"""Amaranth-sim test of phpcheck2.PhpCheck (rule P + rule E) against phpcheck.reference (same rules) and pysat (truth).
Run: ~/venv/bin/python tests/test_phpcheck2.py [n_random] [--alpha]"""
import random, sys, os, lzma
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from amaranth.sim import Simulator
from phpcheck2 import PhpCheck, reference, MTD


def run_hw(cls, nv, max_cycles=2_000_000, gap=1):
    dut = PhpCheck()
    out = {}

    async def tb(ctx):
        ctx.set(dut.clear, 1)
        for _ in range(MTD + 4):
            await ctx.tick()
        ctx.set(dut.clear, 0)
        ctx.set(dut.nvars, nv)
        for c in cls:
            for x in list(c) + [0]:
                ctx.set(dut.ld_valid, 1); ctx.set(dut.ld_data, x)
                await ctx.tick()
                ctx.set(dut.ld_valid, 0)
                for _ in range(gap):
                    await ctx.tick()
        ctx.set(dut.go, 1); await ctx.tick(); ctx.set(dut.go, 0)
        n = 0
        while not ctx.get(dut.done) and n < max_cycles:
            await ctx.tick(); n += 1
        out.update(done=ctx.get(dut.done), unsat=ctx.get(dut.unsat), npig=ctx.get(dut.npig),
                   kk=ctx.get(dut.kk), clq1=ctx.get(dut.clq1), clq2=ctx.get(dut.clq2), neo=ctx.get(dut.neo),
                   cyc=n)

    sim = Simulator(dut); sim.add_clock(1e-8); sim.add_testbench(tb)
    sim.run()
    return out


def colouring(rng, n, k, p_edge, clique=0, pairs=False):
    """n nodes (pigeons) x k colours; graph edges -> same-colour binaries (+ partner binaries if pairs)"""
    var = lambda i, c: i * k + c + 1
    edges = set()
    nodes = list(range(n))
    rng.shuffle(nodes)
    cl_nodes = nodes[:clique]
    for i in range(n):
        for j in range(i + 1, n):
            if (i in cl_nodes and j in cl_nodes) or rng.random() < p_edge:
                edges.add((i, j))
    cls = [[var(i, c) for c in range(k)] for i in range(n)]
    for i, j in edges:
        for c in range(k):
            cls.append([-var(i, c), -var(j, c)])
            if pairs:
                q = c ^ 1
                if q < k:
                    cls.append([-var(i, c), -var(j, q)])
    return n * k, cls


def mutate(rng, nv, cls):
    cls = [list(c) for c in cls]
    r = rng.random()
    bins = [i for i, c in enumerate(cls) if len(c) == 2]
    if r < 0.15 and bins:                       # drop one binary
        cls.pop(rng.choice(bins))
    elif r < 0.25:                              # drop one pigeon
        pig = [i for i, c in enumerate(cls) if len(c) > 2]
        if pig: cls.pop(rng.choice(pig))
    elif r < 0.35 and cls:                      # duplicate clauses
        for _ in range(rng.randint(1, 5)):
            cls.append(list(rng.choice(cls)))
    elif r < 0.45:                              # shuffled variable numbering
        perm = list(range(1, nv + 1)); rng.shuffle(perm)
        cls = [[(perm[abs(x) - 1] if x > 0 else -perm[abs(x) - 1]) for x in c] for c in cls]
    elif r < 0.5:                               # shuffle literal order inside pigeon clauses
        for c in cls:
            if len(c) > 2: rng.shuffle(c)
    elif r < 0.55:                              # a pigeon with a duplicate var / mixed sign
        pig = [c for c in cls if len(c) > 2]
        if pig:
            c = rng.choice(pig)
            if rng.random() < 0.5: c[-1] = c[0]
            else: c[-1] = -c[-1]
    elif r < 0.6:                               # degenerate binaries (-a v -a), positive binaries
        a = rng.randint(1, nv); cls.append([-a, -a]); cls.append([a, rng.randint(1, nv)])
    if rng.random() < 0.5:
        rng.shuffle(cls)
    return cls


def matching(rng, n):
    """perfect matching on K_n: vars = edges, each vertex exactly one incident edge (UNSAT iff n odd)"""
    eid = {}
    for i in range(n):
        for j in range(i + 1, n):
            eid[(i, j)] = len(eid) + 1
    e = lambda i, j: eid[(min(i, j), max(i, j))]
    cls = []
    for i in range(n):
        inc = [e(i, j) for j in range(n) if j != i]
        rng.shuffle(inc)
        cls.append(inc)
        for a in range(len(inc)):
            for b in range(a + 1, len(inc)):
                cls.append([-inc[a], -inc[b]])
    return len(eid), cls


def gen_e(rng):
    nv, cls = matching(rng, rng.randint(4, 11))
    return nv, mutate(rng, nv, cls)


def gen(rng):
    if rng.random() < 0.3:
        return gen_e(rng)
    k = rng.randint(3, 6)
    pairs = rng.random() < 0.3
    ncls = (k + 1) // 2 if pairs else k
    n = rng.randint(2, min(14, 31 // 1))
    clique = rng.choice([0, ncls, ncls + 1, min(n, ncls + 2)])   # at the limit / one above
    clique = min(clique, n)
    nv, cls = colouring(rng, n, k, rng.choice([0.0, 0.3, 0.7]), clique, pairs)
    if rng.random() < 0.3:                      # noise clauses
        for _ in range(rng.randint(1, 6)):
            L = rng.randint(1, 4)
            cls.append([rng.choice([-1, 1]) * rng.randint(1, nv) for _ in range(L)])
    return nv, mutate(rng, nv, cls)


def load_cnf(path):
    cls = []; cur = []; nv = 0
    op = lzma.open if path.endswith('.xz') else open
    for l in op(path, 'rt'):
        if l.startswith('p'):
            nv = int(l.split()[2]); continue
        if not l.strip() or l[0] in 'c%': continue
        for t in l.split():
            v = int(t)
            if v == 0: cls.append(cur); cur = []
            else: cur.append(v)
    return nv, cls


def check(name, nv, cls, truth=True):
    hw = run_hw(cls, nv)
    ref = reference(cls)
    flag = ''
    if not hw['done']:
        flag = 'NOT DONE'
    elif (bool(hw['unsat']), hw['npig'], hw['kk'], hw['clq1'], hw['clq2'], hw['neo']) != \
            (ref[0], ref[1], ref[2], ref[3], ref[4], ref[5]):
        flag = 'mismatch vs ref'
    if truth and hw['unsat']:
        from pysat.solvers import Minisat22
        s = Minisat22(bootstrap_with=cls); sat = s.solve(); s.delete()
        if sat:
            flag = '!!! WRONG UNSAT'
    print(name, 'nv', nv, 'ncl', len(cls), 'hw', hw, 'ref', ref, flag, flush=True)
    return flag == ''


def test_random_small():
    rng = random.Random(3)
    assert all(check(f'r{t}', *gen(rng)) for t in range(12))


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 60
    rng = random.Random(11)
    bad = 0; nun = 0
    for t in range(n):
        nv, cls = gen(rng)
        ok = check(f'r{t}', nv, cls)
        bad += not ok
    if '--alpha' in sys.argv:
        for name in ['MRB0-106', 'MRB0-023', 'MRB0-068', 'MRB0-074', 'MRB0-076', 'MRB1-7aaf3275cbe2', 'MRB0-027',
                     'MRB1-80323cb8c560', 'MRB1-b5aaab86d168']:
            nv, cls = load_cnf(f'/srv/instances/{name}.cnf.xz')
            bad += not check(name, nv, cls, truth=False)
    print('bad', bad)
