# Verilator simulation harness

Drives `Solver` (solver.py) directly through its port interface, the same way
`design.py` does: abort (held high, sizes zeroed, >=3 cycles and until `idle`),
sizes, clause stream (only while `load_ready`, one word/cycle max), 1-cycle
`start`, wait for `done`/`rejected`, then read the model (`model_addr` 0..nvars-1,
`model_val` sampled one cycle later, starting 8 cycles after `done`) and check every clause.
Capacity constants are ignored by the tb (run_tests.py notes over-cap instances).

Everything runs in the mrg-sandbox docker image (Verilator is not on the host).
The built binary is static enough to also run directly on the host.

```sh
sim/sim.sh /srv/instances/MRB0-001.cnf.xz my.cnf          # rebuild if *.py changed, then run
sim/sim.sh --max-cycles 5000000 --repeat 2 a.cnf b.cnf.xz  # repeat: cycle-exact reproducibility check
sim/sim.sh --show-model small.cnf                          # print the model read back
TRACE=1 sim/sim.sh --trace /tmp/w.vcd small.cnf            # VCD (separate trace build)
MODULE=sim.fake_solver CLS=FakeAllTrue sim/sim.sh x.cnf    # simulate a variant class
sim/build/solver.Solver/Vsolver ...                         # host binary, after a build

~/venv/bin/python sim/run_tests.py random -n 300 [--seed 1] [--repeat]   # vs pysat
~/venv/bin/python sim/run_tests.py bench --max-cycles 50000000 [--filter 'MRB0-0*']
~/venv/bin/python sim/run_tests.py expected --timeout 60   # (re)fill sim/expected.json
~/venv/bin/python sim/run_tests.py files a.cnf b.cnf.xz
~/venv/bin/python sim/gen_xor.py && ~/venv/bin/python sim/run_tests.py -j 3 files sim/gen/xor/*.cnf   # 420 XOR pre-phase tests (pysat-labelled, see docstring)
~/venv/bin/python sim/gen_php.py && ~/venv/bin/python sim/php_check.py --ref-only   # 300 pigeonhole pre-phase tests; sim/php_check.py LOG compares a solver21x sim log
~/venv/bin/python sim/gen_pad.py   # arena-overflow (padded) XOR/PHP sets for solver22; check with sim/pad_check.py
```

tb options: `--max-cycles N` (default 10M), `--idle-cap N`, `--load-gap N` (idle
cycles between load words), `--repeat N`, `--files-from F|-`, `--no-model`,
`--show-model`, `--model-delay N`, `--trace F` (TRACE=1 builds only).

Output, one line per run:
`name result=SAT|UNSAT|UNKNOWN|REJECTED|TIMEOUT cycles=N model=ok|BAD|- info=N idle=N load=N [IDLE_SLOW] [repro=same|DIFF]`
(`cycles` counts from the start pulse to done; `idle` = cycles from abort rising to idle;
`load` = cycles spent streaming the clauses.) Exit 1 on a BAD model or protocol error, 2 on a repro mismatch.

run_tests.py flags `!!! FAIL` for: UNSAT on a SAT instance (critical), SAT on UNSAT,
bad model, protocol errors, idle >1000 cycles after abort, non-reproducible runs.
UNKNOWN/TIMEOUT/REJECTED are only counted. Random instances go to `sim/gen/` (ignored by git).

Files: `gen_verilog.py` (Verilog for the Solver alone; `abort` port is renamed
`abort_in` because Verilator mangles `abort`), `build.sh` (in-container build, cached
by a hash of the repo-root *.py and sim sources, output in `sim/build/<module>.<cls>/`),
`tb.cpp`, `sim.sh`, `run_tests.py`, `fake_solver.py` (harness self-test solvers),
`expected.json` (pysat answers for /srv/instances, UNKNOWN = not solved in 60 s).
