"""Small random CNFs through the Solver interface in the Amaranth simulator."""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from amaranth.sim import Simulator
import importlib
# SOLVER_MODULE / SOLVER_CLS select a variant (default solver.Solver)
Solver = getattr(importlib.import_module(os.environ.get("SOLVER_MODULE", "solver")),
                 os.environ.get("SOLVER_CLS", "Solver"))


def brute(nv, cls):
    for bits in itertools.product([False, True], repeat=nv):
        if all(any((l > 0) == bits[abs(l) - 1] for l in c) for c in cls):
            return True
    return False


def run(nv, cls, max_cycles=200000):
    dut = Solver()
    out = {}

    async def bench(ctx):
        ctx.set(dut.abort, 1)
        for _ in range(3):
            await ctx.tick()
        ctx.set(dut.abort, 0)
        n = 0
        while not ctx.get(dut.idle):
            await ctx.tick(); n += 1
            assert n < 20000
        ctx.set(dut.nvars, nv); ctx.set(dut.nclauses, len(cls))
        ctx.set(dut.nlits, sum(len(c) for c in cls))
        words = [w for c in cls for w in list(c) + [0]]
        for w in words:
            while not ctx.get(dut.load_ready):
                await ctx.tick()
            ctx.set(dut.load_valid, 1); ctx.set(dut.load_data, w)
            await ctx.tick()
            ctx.set(dut.load_valid, 0)
        ctx.set(dut.start, 1); await ctx.tick(); ctx.set(dut.start, 0)
        cyc = 0
        while True:
            if ctx.get(dut.done):
                out['res'] = ctx.get(dut.result); break
            if ctx.get(dut.rejected):
                out['res'] = 'rej'; break
            await ctx.tick(); cyc += 1
            if cyc > max_cycles:
                out['res'] = 'timeout'; return
        out['cyc'] = cyc
        if out['res'] == 1:
            await ctx.tick()
            model = []
            for v in range(nv):
                ctx.set(dut.model_addr, v); await ctx.tick()
                model.append(ctx.get(dut.model_val))
            out['model'] = model

    sim = Simulator(dut)
    sim.add_clock(1e-8)
    sim.add_testbench(bench)
    sim.run()
    return out


def check(nv, cls):
    exp = brute(nv, cls)
    o = run(nv, cls)
    if o['res'] == 1:
        m = o['model']
        assert all(any((l > 0) == bool(m[abs(l) - 1]) for l in c) for c in cls), "bad model"
        assert exp
    elif o['res'] == 2:
        assert not exp, "WRONG UNSAT"
    else:
        raise AssertionError(f"unexpected {o}")
    return o


def test_random_small():
    rng = random.Random(1)
    for i in range(25):
        nv = rng.randint(3, 12)
        nc = int(nv * rng.uniform(3.0, 6.0))
        cls = [[rng.choice([-1, 1]) * rng.randint(1, nv) for _ in range(rng.randint(1, 4))] for _ in range(nc)]
        check(nv, cls)


def test_edge():
    check(1, [[1], [-1]])
    check(2, [[1, 1], [-1, 2], [-2, -2]])
    check(2, [[1, -1], [2]])
    check(3, [])
    check(2, [[1, 2], [-1, 2], [1, -2], [-1, -2]])


if __name__ == "__main__":
    test_edge(); print("edge ok")
    test_random_small(); print("random ok")
