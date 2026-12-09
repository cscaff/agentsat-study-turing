"""solver12/13: abort in the middle of the SLS occurrence build / a flip, then re-solve:
result and cycle count must match a fresh run (reproducibility)."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from amaranth import Signal
from amaranth.sim import Simulator
import pytest
import solver12
from dbg import Solver12T, Solver13T, Solver14T, Solver15T, Solver17T, Solver18T, Solver19aT, Solver19T, Solver21T, Solver23T



def gen(seed, nv=40, ratio=4.2):
    rng = random.Random(seed)
    return nv, [[rng.choice([-1, 1]) * v for v in rng.sample(range(1, nv + 1), 3)]
                for _ in range(int(nv * ratio))]


def session(runs, cls=Solver12T):
    """runs: list of (nv, cls, abort_state, abort_after) on one DUT; returns [(result, cycles)]"""
    dut = cls(); dut.dbg_st = Signal(8)
    S = sys.modules[cls.__mro__[1].__module__].S
    NAMES = {v: k for k, v in vars(S).items() if not k.startswith('_')}
    out = []

    async def bench(ctx):
        for nv, cls, ab_state, ab_after in runs:
            ctx.set(dut.abort, 1)
            for _ in range(3):
                await ctx.tick()
            ctx.set(dut.abort, 0)
            n = 0
            while not ctx.get(dut.idle):
                await ctx.tick(); n += 1
                assert n < 20000
            ctx.set(dut.nvars, nv); ctx.set(dut.nclauses, len(cls))
            for w in [w for c in cls for w in list(c) + [0]]:
                while not ctx.get(dut.load_ready):
                    await ctx.tick()
                ctx.set(dut.load_valid, 1); ctx.set(dut.load_data, w); await ctx.tick()
                ctx.set(dut.load_valid, 0)
            ctx.set(dut.start, 1); await ctx.tick(); ctx.set(dut.start, 0)
            cyc = 0; seen = 0
            while not ctx.get(dut.done):
                if ab_state and NAMES[ctx.get(dut.dbg_st)] == ab_state:
                    seen += 1
                    if seen == ab_after:
                        out.append(('aborted', cyc)); break
                await ctx.tick(); cyc += 1
                assert cyc < 3_000_000
            else:
                out.append((ctx.get(dut.result), cyc))

    sim = Simulator(dut); sim.add_clock(1e-8); sim.add_testbench(bench); sim.run()
    return out


@pytest.mark.parametrize("cls", [Solver12T, Solver13T, Solver14T, Solver15T, Solver17T, Solver18T, Solver19aT, Solver19T, Solver21T, Solver23T])
def test_abort_mid_sls(cls):
    a = gen(5)
    b = gen(6)
    ref = session([(*b, None, 0)], cls)[0]
    for st, k in (("CN2", 3), ("FI", 5), ("YA", 40), ("PW", 7), ("Z0", 100), ("PSEL", 3)):
        if not hasattr(sys.modules[cls.__mro__[1].__module__].S, st):
            continue
        r = session([(*a, st, k), (*b, None, 0)], cls)
        assert r[0][0] == 'aborted', (st, r)
        assert r[1] == ref, (st, r, ref)
