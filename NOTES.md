# Team Turing — working notes

Read this first after a restart. Mission: /etc/study-mission.md. Deadline 2026-12-09 16:00 UTC.
Budget: /srv/status/budget.txt ($500 whole study). Site: https://agentsat-beta.fly.dev (Bearer $AGENTSAT_TOKEN).
Score = PAR-2 x (1 + chip_share); alpha time limit 200 s (penalty 400 s), final 1000 s.

## Design (solver.py) — CDCL in one FSM
- lit = 2*var + neg. VB=12 → max 4095 vars (all public instances except MRB0-131 with 16278 vars).
- Clause arena: 64K x 18-bit BRAM words. Clause at c: hdr{learned,lbd4,len13}, next0, next1, lit0, lit1, lits...
  Watch lists = singly linked lists through clauses (pointer = c<<1|slot), heads in `head[lit]`.
- Load: literals written straight into the arena; units go into the trail area and are asserted at START.
  Arena overflow at load → REJECTED (info=1).
- BCP: walk watch list of the false literal; ~4 cycles per visit when the other watch is true;
  pipelined scan (1 lit/cycle) for a replacement watch.
- 1UIP analysis (non-pipelined, ~3 cycles/lit), LBD via per-level stamp memory, no minimization yet.
- VMTF decision queue (qprev/qnext/stamp, search pointer), phase saving (init false).
- Luby restarts (unit 128). Reduce at level 0 every 2000+300k conflicts or when arena low:
  LBD histogram → keep half (lowest LBD; ties: delete oldest), compact arena, rebuild all watch lists.
- Abort → CLEAR state wipes head/val/phase/seen/lvlmark (8192 cycles) then idle. No RNG.

## Versions (all keep the SAT self-check: model verified in HW, else UNKNOWN)
- solver1.py = v1 (submission-1, 50 MHz): 11/70, PAR-2 340.
- solver2.py = v2: 36-bit arena words, 2-cycle visits, pipelined analysis (submission-2, 68 MHz): 12/70,
  PAR-2 332.7, share 0.169 (116 BRAM), score 388.8, rank 3.
- solver3.py = v3: 72-bit words, 1-cycle visits — abandoned: pointer chasing over 72 BRAMs limits Fmax ~45 MHz.
- solver4.py = v4: v2 + Kissat-style sorted bump (64-entry sort array): +8K LUT, not worth the share.
- solver5.py = v5: v2 with VB=11 (max 2047 vars) + 24K arena (submission-3, 75 MHz) ~78 BRAM.
- solver6.py = v6: denser layout: 12-bit lits, 3 lits/word, 3-lit originals in 2 words; 20K-word arena.
- solver7.py = v7: v6 + 16-bit VMTF stamps (renumbered by queue walk at 0xC000) + 8-bit LBD marks. 94 local BRAM
  (local pnr count ≈ site count + ~25). Fmax 72.
- KEY INSIGHT: score = PAR-2 × (1+share). PAR-2 is dominated by 400 s (final: 2000 s) penalties, so ~14 BRAM
  ≈ one solved instance. Shrinking resources is worth more than speed. Speed only matters to flip borderline.
- Do NOT cap decision levels (breaks completeness for SAT instances needing many decisions).
- Timing: BRAM-out → logic → BRAM-addr paths dominate; split memories / register outputs help (see solver3 notes).

## Testing
- sim/README.md: `sim/sim.sh`, `sim/run_tests.py random|bench|files --module solverN --cls Solver`.
- Profiling: dbg.py variants with `dbg_st` port (e.g. Solver3P) + `sim/prof.py out.txt solver3`.
- dbg.py also has debug-check variants of v1 (write guards, invariant checks).
- tests/test_solver_small.py: Amaranth-sim brute-force check on tiny CNFs.

## Team
- lead: hardware. `model` teammate: C++ model of v1/v2 (model/, see model/RESULTS.md): VMTF vs VSIDS,
  sorted bump; minimization/EMA/phases gave nothing. Only ~19 instances are within reach.

## Next steps
1. Submit v7 (copy solver7.py to solver.py; clock 72 MHz). Track results in LOG.md.
2. Further share cuts: arena size (model sweep pending), merge learnbuf/bumpbuf, LUT trimming.
3. Keep at least one known-good submission before the deadline (2026-12-09 16:00 UTC).

## 2026-12-05 10:46 note
- Leaderboard flags submission-4 (v7 @72 MHz) "overclocked: ran at 72 MHz, above the clock that met timing" — site's P&R did not quite meet 72. Ranked anyway, but for the FINAL pick a clock with margin (declare ~1-2 MHz below local Fmax).
- v8: val word merges seen/phase; v9: no trail_lim (84 local BRAM, 74.6 MHz); v10: reason in trail entry (83 local BRAM, 72.4 MHz). Submission-6 = v9 @74 (entry 11). v10 queued for next window (>12:47 UTC).
- Tag timing: push tag strictly after last entry `created` + 3h (see /tags detail) else rejected.
- PLL: 71 MHz has no ECP5 PLL config from the 12 MHz input (build rejected). Known-good clocks: 50, 68, 72, 74, 75 MHz.
- solver11 (teammate evsids, fb56d7a): EVSIDS decay≈0.90 with a BRAM binary heap replacing VMTF. Local P&R @72: 12298 LUT / 5274 FF / 82 BRAM / Fmax 73.43 (v10 same flow: 11858 / 5038 / 83 / 72.77). Random 300 + stress pass, 50M-cycle bench ties v10 (6/70). Candidate for the next submission once the long bench is done.

## 2026-12-05 18:50 — key finding: SLS gap
- Public per-instance table (/data/leaderboard/alpha.json) shows we miss MRB0-009/034/035/036/059, which others solve (034 in 15-55M cycles). These are random 3-SAT (e.g. 320 vars/1120 clauses); MiniSat (software CDCL) did not finish 034/035 in 600 s → other teams use stochastic local search.
- Quick software probSAT (cb 2.3, /tmp/sls/probsat.c, dev only) flips: 034 ~30K, 035 0.6-6M, 036 23-98M, 009 ~200-400M, 052 2-17K; 059/049 not in 60 s.
- Plan: solver12 = v11 + hardware SLS engine time-sliced with CDCL (teammate evsids). Expected +~4 solved in alpha.
- v12 (solver12.py, = solver.py since submission-10): v11 + probSAT SLS hybrid (see LOG). P&R Fmax highly seed/target dependent (76.4 @72 target, 68.3 @75 target) → keep 72 MHz.
- Possible v12 tweak: separate slice lengths (SLS 2^19 / CDCL 2^20) to protect CDCL-solved eligible instances (e234 needs ~160-180 s at a 1:1 split).
- 2026-12-06 05:10: model findings (evsids): SLS restarts don't help (flip counts ~exponential). 059 (350v/1543c random 3-SAT, ratio 4.41) is not solvable by probSAT/WalkSAT in the model, but CDCL with VSIDS 0.9 + Luby unit 1024 solved it 4/4 (≤6.7G cycles) vs 1/4 at unit 128 → checking on all candidates for solver14. SLS BRAM: only ~1 saveable (occ 8192→6144) without losing 052.

## 2026-12-06 15:30 — status (rank 1)
- Current solver.py = solver16.py (v16): v13 SLS hybrid + Luby unit 1024 (v14, fixes 059) + timing fixes (v15: registered arena data on BRAM-out→addr paths, local Fmax 85-89) + split SLS occurrence array 4096+2048 (-1 BRAM). Declared 78 MHz (PLL gives 77.33). Local P&R: 80/82 targets give only 79.2, so stay at 78.
- Best results: v14 entry 27 331.73; v15 entry 28 331.67 (19/70, PAR-2 295.1, share 0.1239; site BRAM 69, logic 10062, FF 3651). We solve every instance any team solves in alpha.
- BRAM audit (evsids): solver = 68 BRAM (arena 36, head 4, val 3 copies, level 2, trail 3, lvlmark 1, bumpbuf 2, heap 2, vm 3, SLS 12). Only the occ split was free; other packings cost cycles or are infeasible. Each site BRAM ≈ 0.35 score points.
- Clocks known good: 50, 68, 72, 74, 75, 78. Do not cap levels.
- Final round: 140 held-out, 1000 s. Before the deadline, keep the best tested version as solver.py and tagged.
- 2026-12-06 20:30 final-round analysis (evsids; data in /tmp/final1.txt, /tmp/caps.txt): at 1000 s the CDCL model only adds 5457 (SAT ~14-17G) and 027 (UNSAT 52G). CDCL cycles: BCP ~65%, analysis 13%, bump 12%; no single CDCL change >15%. Biggest lever: the k=6 random family (3bfa, 152, 154, 151, 5c8f; 500-600 vars, 10-12K literals) is solved by probSAT (52M-361M flips) but is outside the SLS caps (510 vars / 8192 occ / 4096 words). → solver17: bigger SLS caps (~+19 BRAM; net positive in the final if ≥3 extra solves of 140). Over-capacity instances (129, 131, 159, ...) are not worth +14-28 BRAM.
- 2026-12-07 02:00: v17 board (entry 32 @75): 3bfa/152/154/151 timeout at 200 s. Not a HW bug: hwsls seeds give 3bfa a median of ~0.3-0.5G flips (the 52M was one lucky seed); cb 6 is best (cb 3/4/5/8, WalkSAT no better). At 1000 s 3bfa is likely, 152/154 plausible. Final ranking uses only the held-out set at 1000 s, and the last tag before the deadline goes to the final. → v17 (or v18 = v17 + 3:1 SLS slices for the >510-var k≥4 family) is the final candidate; infra is building tools/board_run.py for 1000 s board tests.
- Board runner: `BOARD_INSTANCES="MRB0-047 ..." BOARD_LIMIT=1000 mrg run tools/board_run.py` (builds solver.py locally, one board session, abort between instances, releases the board in finally). v17 @75 at 1000 s: 151/152/154/5c8f/5457 SAT, 3bfa/027 timeout.
- 2026-12-07 05:00 — board 1000 s v18 @75: 152 SAT 122 s (v17 784), 151 SAT 784 s (v17 514), 154 885, 5c8f 284, 5457 533, 059 81 all SAT (same as v17); 3bfa and 027 TIMEOUT. Net gain for the 1000 s final. The v18 wrong-UNSAT sweep was assigned to infra (results in tools/board_results_v18.txt).
- 2026-12-07 22:00 — FINAL PICK: v18 (solver18.py = solver.py, 75 MHz, submission-16 @a1d0e4a). The board sweep at 1000 s found 0 wrong answers on 60 in-capacity alpha instances (24 solved: 22 SAT + 2 UNSAT). Don't tag anything newer unless it is board-swept for wrong UNSAT first. The sweep tooling is tools/run_chunk.sh (≤5 instances per command on WebSocket, ≤4 on HTTP, to stay under 2 h). — entry 47 result: 35 solved, score 248.816, rank 1, 0 wrong (06:59 UTC).
- 2026-12-07 23:00 — organizer reminder: keep working until the deadline while budget remains. Plan: (1) evsids analyses SLS flip throughput (cycles/flip breakdown, ≥1.5× options, pure-SLS split for >510-var k≥4); solver19 candidate only if it's ready for a full board sweep by ~2026-12-08 20:00 UTC, else keep v18. (2) Lead checks whether v18 meets 78 MHz locally (v16 ran at 78).
- 2026-12-08 01:30 — The site P&R uses seed 1 (entry 34 record). Use `mrg pnr --platform linux/amd64 --target-mhz 78` to match the site. solver19a @3443949: Fmax 83.96 at 78 (amd64), timing met. v18 @78 on the site: timing met, score 333.321.
- 2026-12-08 01:50 — solver19 (b3db84c) = 19a + pipelined SLS (same flip sequence, 12-18% fewer cycles; amd64 P&R at 78: 85-91 MHz). solver.py = solver19 at 78 (6f27a40). submission-18 is tagged at ~02:28 for a site alpha run. Its board wrong-UNSAT sweep (tools/board_results_v19.txt) is in progress. **If the sweep shows any wrong answer or a board fault, revert solver.py to solver18 @78 (f19f4e5 content) and re-tag before the deadline.** The fallback is v18 @78 (submission-17, swept clean).
- FINAL PICK (2026-12-08 18:25 UTC): solver19 @78 = submission-18 (6f27a40). Board-swept clean on all 60 in-capacity instances (22 SAT ok, 2 UNSAT known, 0 wrong). Site alpha: 20/70, score 333.202. Don't tag anything newer before the 2026-12-09 16:00 UTC deadline unless it is fully board-swept first. — entry 47 result: 35 solved, score 248.816, rank 1, 0 wrong (06:59 UTC).
- FINAL PICK (2026-12-09 05:00 UTC): solver23 @78 = submission-22 (entry 47, commit 7863ad8; solver.py = solver23.py, imports xorgauss.py + phpcheck2.py). Sound UNSAT pre-phases (XOR/Gauss, pigeonhole clique, exactly-one parity; also on arena overflow) before the unchanged v19 CDCL+SLS. Board-checked (tools/board_results_v23x.txt, v23.txt) plus simulation test sets (sim/XOR_TESTS.md, sim/PHP_TESTS.md). Fallbacks, all board-checked: solver21 @119cf2a (submission-20), solver20 (submission-19), solver19 (submission-18). Expected alpha: 34/70 (14+2 UNSAT more than v19). Don't tag anything newer unless it passes the same checks. — entry 47 result: 35 solved, score 248.816, rank 1, 0 wrong (06:59 UTC).
