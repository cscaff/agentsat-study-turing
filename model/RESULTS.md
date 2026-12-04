# Model experiments (estimated PAR-2 over the 70 benchmark instances)

`model/cdcl.cpp` mirrors the v1 hardware (solver.py) exactly with default flags: on random
3-SAT (100-150 vars) the conflict trajectory is identical to the Verilator sim and the
cycle count matches within 0.05%. Budget = 200 s at 50 MHz (1e10 cycles); unsolved = 400 s.
PAR-2 = mean over 70 instances (MRB0-131 has 16278 vars and is always rejected).
Rows produced by `python3 model/run.py --record "..." -- <opts>`.

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| baseline v1 | `` | 11/70 | 9/2 | 339.8 |
