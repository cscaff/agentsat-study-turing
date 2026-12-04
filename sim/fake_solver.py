"""Fake solvers for testing the harness itself (not real solvers).

FakeAllTrue: stalls load_ready every other cycle, counts loaded words, then after
`words` cycles answers SAT with the all-true model (model_val registered, one cycle
after model_addr). info = number of words loaded. Only correct when all-true satisfies.
FakeUnsat: answers UNSAT after 10 cycles (to check that run_tests flags wrong UNSAT).
Use: MODULE=sim.fake_solver CLS=FakeAllTrue sim/sim.sh ...
"""
from amaranth import Elaboratable, Module, Signal
from solver import Solver


class FakeAllTrue(Solver):
    def elaborate(self, platform):
        m = Module()
        busy = Signal()
        cnt = Signal(32)
        words = Signal(32)
        toggle = Signal()
        m.d.sync += toggle.eq(~toggle)
        m.d.comb += [self.idle.eq(~busy & (cnt == 0)), self.load_ready.eq(toggle), self.info.eq(words)]
        m.d.sync += self.model_val.eq(1)
        with m.If(self.abort):
            m.d.sync += [busy.eq(0), cnt.eq(0), words.eq(0), self.done.eq(0)]
        with m.Else():
            with m.If(self.load_valid):
                m.d.sync += words.eq(words + 1)
            with m.If(self.start):
                m.d.sync += [busy.eq(1), cnt.eq(words)]
            with m.If(busy):
                with m.If(cnt != 0):
                    m.d.sync += cnt.eq(cnt - 1)
                with m.Else():
                    m.d.sync += [self.done.eq(1), self.result.eq(1), busy.eq(0)]
        return m


class FakeUnsat(Solver):
    def elaborate(self, platform):
        m = Module()
        cnt = Signal(8)
        run = Signal()
        m.d.comb += [self.idle.eq(~run), self.load_ready.eq(1)]
        with m.If(self.abort):
            m.d.sync += [run.eq(0), cnt.eq(0), self.done.eq(0)]
        with m.Elif(self.start):
            m.d.sync += run.eq(1)
        with m.Elif(run & (cnt < 10)):
            m.d.sync += cnt.eq(cnt + 1)
        with m.Elif(run):
            m.d.sync += [self.done.eq(1), self.result.eq(2)]
        return m
