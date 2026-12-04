# Model experiments (estimated PAR-2 over the 70 benchmark instances)

`model/cdcl.cpp` mirrors the v1 hardware (solver.py) exactly with default flags: on random
3-SAT (100-150 vars) the conflict trajectory is identical to the Verilator sim and the
cycle count matches within 0.05%. Budget = 200 s at 50 MHz (1e10 cycles); unsolved = 400 s.
PAR-2 = mean over 70 instances (MRB0-131 has 16278 vars and is always rejected).
Rows produced by `python3 model/run.py --record "..." -- <opts>`.

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| baseline v1 | `` | 11/70 | 9/2 | 339.8 |
| + recursive minimization | `--minimize recursive` | 11/70 | 9/2 | 340.3 |
| + local minimization | `--minimize local` | 12/70 | 10/2 | 335.3 |
| EMA restarts (glucose 1/32, 1/4096, 1.25) | `--restart ema` | 11/70 | 9/2 | 339.1 |

## Candidate subset (19 instances x 4 shuffles; other 51 counted unsolved)

| experiment | options | solved (avg/seed) | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| baseline v1 | `` | 12.25/19 | 10.25/2 | 333.7 |
| + local minimization | `--minimize local` | 11.5/19 | 9.5/2 | 337.8 |
| + recursive minimization | `--minimize recursive` | 11.75/19 | 9.75/2 | 336.8 |
| EMA restarts (glucose 1/32, 1/4096, 1.25) | `--restart ema` | 11.25/19 | 9.25/2 | 338.4 |
| VSIDS (decay 0.95) | `--decide vsids` | 13/19 | 11/2 | 329.1 |
| target phases + rephase (B,O,B,I) 1000 | `--phase target --rephase 1000` | 10/19 | 8/2 | 343.6 |
| no restarts | `--restart none` | 11.5/19 | 9.5/2 | 337.8 |
| arena 256K words | `--arena 262144` | 11.25/19 | 9.25/2 | 340.1 |
| 2x faster BCP costs | `--fast-bcp` | 12.75/19 | 10.75/2 | 330.7 |
| mode switch EMA/Luby1024 + target | `--restart switch --phase target --rephase 1000` | 11/19 | 9/2 | 339.9 |

## Borderline subset (9 SAT instances x 8 shuffles: MRB0-047/049/052/058/059/061/062/195, MRB1-e234; PAR-2 = subset mean)

| experiment | options | solved (avg/seed) | SAT/UNSAT | subset PAR-2 (s) |
|---|---|---|---|---|
