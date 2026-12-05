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
| baseline v1 | `` | 6.125/9 | 6.125/0 | 153.9 |
| VSIDS 0.95 | `--decide vsids` | 6.875/9 | 6.875/0 | 123.8 |
| VSIDS 0.95 + fast BCP | `--decide vsids --fast-bcp` | 7.625/9 | 7.625/0 | 94.7 |
| VSIDS 0.95 + recursive min | `--decide vsids --minimize recursive` | 6.625/9 | 6.625/0 | 139.0 |
| VSIDS 0.95 + EMA restarts | `--decide vsids --restart ema` | 7/9 | 7/0 | 121.8 |
| VSIDS 0.95 + luby 512 | `--decide vsids --luby-unit 512` | 7/9 | 7/0 | 113.3 |
| VSIDS 0.90 | `--decide vsids --vsids-decay 0.9` | 7.5/9 | 7.5/0 | 99.6 |
| VSIDS 0.99 | `--decide vsids --vsids-decay 0.99` | 6.375/9 | 6.375/0 | 143.3 |
| VMTF + fast BCP | `--fast-bcp` | 6.5/9 | 6.5/0 | 134.8 |
| VSIDS 0.85 | `--decide vsids --vsids-decay 0.85` | 7.375/9 | 7.375/0 | 110.9 |
| VSIDS 0.80 | `--decide vsids --vsids-decay 0.8` | 6.875/9 | 6.875/0 | 124.2 |
| VSIDS 0.90 + luby 512 | `--decide vsids --vsids-decay 0.9 --luby-unit 512` | 7.125/9 | 7.125/0 | 117.1 |
| VSIDS 0.90 + fast BCP | `--decide vsids --vsids-decay 0.9 --fast-bcp` | 7.625/9 | 7.625/0 | 85.8 |
| VSIDS 0.90 + protect LBD<=2 | `--decide vsids --vsids-decay 0.9 --protect-lbd 2` | 6.25/9 | 6.25/0 | 149.5 |
| VSIDS 0.90 + target phases, rephase 1000 | `--decide vsids --vsids-decay 0.9 --phase target --rephase 1000` | 5.25/9 | 5.25/0 | 179.6 |

## Candidate subset, recommended configs (19 x 4 shuffles, 200 s)

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| VSIDS 0.90 | `--decide vsids --vsids-decay 0.9` | 13.25/19 | 11.25/2 | 327.4 |
| VSIDS 0.90 + fast BCP | `--decide vsids --vsids-decay 0.9 --fast-bcp` | 13.5/19 | 11.5/2 | 325.6 |

## Candidate subset at the final-round limit (1000 s = 5e10 cycles, unsolved = 2000 s; 19 x 2 shuffles)

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| baseline v1 @1000s | `` | 13.5/19 | 11.5/2 | 1625.8 |
| VSIDS 0.90 @1000s | `--decide vsids --vsids-decay 0.9` | 14.5/19 | 12.5/2 | 1599.1 |

## Conclusions (2026-12-04)

- About 51 of the 70 instances are out of reach for every config (most are hard combinatorial
  instances, e.g. MRB0-018 is UNSAT with only 45 vars and is still unsolved after 3.5M
  conflicts). So PAR-2 moves only through about 9 borderline SAT instances. Compare configs on
  the borderline/candidate tables with several shuffles: the single-run full sweep is mostly noise.
- BCP takes about 80% of all cycles (about 3500 cycles/conflict, about 70 cycles per
  propagated literal). The time per conflict is set by BCP speed (and clock).
- Ranked by gain per hardware effort:
  1. EVSIDS with decay 0.90 instead of VMTF: borderline 153.9 -> 99.6 s, candidates 333.7 -> 327.4 s,
     at 1000 s: +1 solved/seed. Needs a binary heap (heap + pos BRAMs) and float-like activities.
     Decay 0.95: 123.8, 0.85: 110.9, 0.80: 124.2, 0.99: 143.3.
  2. Faster BCP (2-cycle watch visit, 2 lits/cycle scan, faster bump): 99.6 -> 85.8 s on top of
     VSIDS (on its own with VMTF: 153.9 -> 134.8). A higher clock helps in the same way.
  3. No gain or a loss here: learned-clause minimization (local/recursive), EMA restarts, no restarts,
     Luby unit 512, target phases + rephasing, LBD<=2 protection, a 256K arena, and the
     EMA/Luby mode switch.

## Follow-up: realistic heap cost (sift-up 3/level, sift-down 5/level, bump 3, fixed-point activities with >>20 rescale) and v2 cost profile

Borderline subset (9 x 8 shuffles, subset-mean PAR-2):

| experiment | options | solved (avg/seed) | SAT/UNSAT | subset PAR-2 (s) |
|---|---|---|---|---|
| v1 + VSIDS 0.90, realistic heap cost @50MHz | `--decide vsids --vsids-decay 0.9` | 6.875/9 | 6.875/0 | 126.7 |
| v2 costs + VMTF @70MHz | `--v2` | 6.5/9 | 6.5/0 | 133.2 |
| v2 costs + VSIDS 0.90 (realistic heap) @70MHz | `--v2 --decide vsids --vsids-decay 0.9` | 7.5/9 | 7.5/0 | 97.9 |
| v2 costs + VMTF bump learned-clause vars only @70MHz | `--v2 --bump learned` | 6.5/9 | 6.5/0 | 139.1 |
| v2 costs + VMTF bump sorted by old stamp @70MHz | `--v2 --bump sorted` | 7.75/9 | 7.75/0 | 91.5 |

Candidate subset (19 x 4 shuffles, full-set PAR-2 estimate):

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| v1 + VSIDS 0.90, realistic heap cost @50MHz | `--decide vsids --vsids-decay 0.9` | 12.5/19 | 10.5/2 | 332.5 |
| v2 costs + VMTF @70MHz | `--v2` | 12.75/19 | 10.75/2 | 330.5 |
| v2 costs + VSIDS 0.90 (realistic heap) @70MHz | `--v2 --decide vsids --vsids-decay 0.9` | 13.25/19 | 11.25/2 | 328.3 |
| v2 costs + VMTF bump learned-clause vars only @70MHz | `--v2 --bump learned` | 12/19 | 10/2 | 334.1 |
| v2 costs + VMTF bump sorted by old stamp @70MHz | `--v2 --bump sorted` | 13.75/19 | 11.75/2 | 325.9 |

Candidate subset at 1000 s (19 x 2 shuffles, unsolved = 2000 s):

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| v2 costs + VMTF @70MHz, 1000 s | `--v2` | 13.5/19 | 11.5/2 | 1621.5 |

Sorted-bump with sort cost charged (borderline 9x8, then candidates 19x4):

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| v2 + VMTF sorted bump, sort cost 2 cyc/var/level @70MHz | `--v2 --bump sorted --cost sort_lvl=2` | 7.5/9 | 7.5/0 | 102.6 |
| v2 + VMTF sorted bump, sort cost 2 cyc/var/level @70MHz | `--v2 --bump sorted --cost sort_lvl=2` | 13.25/19 | 11.25/2 | 327.9 |

Sorted bump at 1000 s (19 x 2):

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| v2 + VMTF sorted bump @70MHz, 1000 s | `--v2 --bump sorted --cost sort_lvl=2` | 14.5/19 | 12.5/2 | 1596.4 |
| v2 costs + VSIDS 0.90 @70MHz, 1000 s | `--v2 --decide vsids --vsids-decay 0.9` | 15/19 | 13/2 | 1586.9 |

### Follow-up conclusions (2026-12-05)
- Realistic heap cost (fixed-point activities) on v1 costs: VSIDS 0.90 = 126.7 s borderline (float/cheap-heap version: 99.6).
  Still better than VMTF (153.9).
- v2 profile at 70 MHz, borderline / candidates / 1000 s solved-of-19:
  VMTF 133.2 / 330.5 / 13.5; VSIDS 0.90 97.9 / 328.3 / 15; VMTF sorted bump (merge-sort cost 2 cyc/var/level)
  102.6 / 327.9 / 14.5 (91.5 / 325.9 if the sort is free); VMTF bump learned-clause vars only 139.1 / 334.1 (worse).
- VMTF with bumps sorted by old stamp (Kissat-style) gets within noise of VSIDS, with no heap and no activities.

## Arena capacity sweep (v2 costs + VMTF, 70 MHz; 19 candidates x 2 shuffles; full-set PAR-2 estimate; load rejects in the text below)

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| v2 layout, cap 8192 words, v2 costs + VMTF @70MHz | `--v2 --layout v2 --cap 8192` | 9.5/19 | 8.5/1 | 349.1 |
| v2 layout, cap 12288 words, v2 costs + VMTF @70MHz | `--v2 --layout v2 --cap 12288` | 10.5/19 | 9.5/1 | 344.3 |
| v2 layout, cap 16384 words, v2 costs + VMTF @70MHz | `--v2 --layout v2 --cap 16384` | 10/19 | 9/1 | 345.6 |
| v2 layout, cap 24576 words, v2 costs + VMTF @70MHz | `--v2 --layout v2 --cap 24576` | 13/19 | 11/2 | 330.5 |
| v2 layout, cap 32768 words, v2 costs + VMTF @70MHz | `--v2 --layout v2 --cap 32768` | 13/19 | 11/2 | 329.9 |
| v3 layout, cap 4096 words, v2 costs + VMTF @70MHz | `--v2 --layout v3 --cap 4096` | 11/19 | 10/1 | 341.1 |
| v3 layout, cap 6144 words, v2 costs + VMTF @70MHz | `--v2 --layout v3 --cap 6144` | 10/19 | 9/1 | 345.5 |
| v3 layout, cap 8192 words, v2 costs + VMTF @70MHz | `--v2 --layout v3 --cap 8192` | 10.5/19 | 9.5/1 | 341.4 |
| v3 layout, cap 12288 words, v2 costs + VMTF @70MHz | `--v2 --layout v3 --cap 12288` | 12.5/19 | 10.5/2 | 333.6 |
| v3 layout, cap 16384 words, v2 costs + VMTF @70MHz | `--v2 --layout v3 --cap 16384` | 11.5/19 | 9.5/2 | 336.7 |

Load rejects over all 70 instances (MRB0-131 is always rejected because it has more than 4095 vars):
- v2 8K: 39 rejected, including the solvable MRB0-100/102/195/196. v2 12K: 26 (incl. 100/195/196). v2 16K: 23 (incl. 100/195/196).
  v2 24K: 4 (131, 159, 207, 208). v2 32K: 2 (131, 159).
- v3 4K: 34 rejected (incl. 100/195/196). v3 6K: 24 (incl. 195/196). v3 8K: 15 (incl. 195/196). v3 12K: 3 (131, 159, 160).
  v3 16K: 2 (131, 159).
- No run gave up for lack of room (GIVEUP) at any capacity. Among the configs that reject no candidate (v2 24K/32K, v3 12K/16K),
  PAR-2 differences (329.9-336.7) come from room-forced reduces moving the search and are within 2-shuffle noise.
- Smallest arenas that keep the whole solved set: v2 24K words (36-bit) or v3 12K words (72-bit).
  The instances these lose (207/208, resp. 160) were never solved by any config.

## v6 layout arena sweep (36-bit words; 3-lit original = 2 words, else 2 + len//3; v2 costs + VMTF, 70 MHz; 19 candidates x 2 shuffles)

| experiment | options | solved | SAT/UNSAT | PAR-2 (s) |
|---|---|---|---|---|
| v6 layout, cap 8192 words, v2 costs + VMTF @70MHz | `--v2 --layout v6 --cap 8192` | 10/19 | 9/1 | 345.9 |
| v6 layout, cap 12288 words, v2 costs + VMTF @70MHz | `--v2 --layout v6 --cap 12288` | 12.5/19 | 11.5/1 | 335.0 |
| v6 layout, cap 16384 words, v2 costs + VMTF @70MHz | `--v2 --layout v6 --cap 16384` | 10.5/19 | 9.5/1 | 342.4 |
| v6 layout, cap 20480 words, v2 costs + VMTF @70MHz | `--v2 --layout v6 --cap 20480` | 12.5/19 | 10.5/2 | 332.3 |

Load rejects over 70 (originals + 8 words must fit): 8K 34 (incl. solvable 100/195/196), 12K 23 (incl. 195/196), 16K 11 (incl. 196;
195 loads but gives up at its first conflict because there is no room for a max-length learned clause, margin 2 + nvars//3),
20K 4 (131, 159, 160, 169: never solved). Only 20K keeps the whole solved set. The 12K row gains on 049/059 from frequent room-forced
reduces, which is within 2-shuffle noise.
