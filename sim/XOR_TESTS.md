# XOR pre-phase test results (2026-12-08, solver20 / xorgauss.py at 84d4ed4)

Test set: `sim/gen_xor.py` (seed 1), 420 CNFs: 292 SAT, 128 UNSAT (pysat labels).

1. Full solver20 (`run_tests.py -j 2 --max-cycles 50000000 --module solver20 files sim/gen/xor/*.cnf`):
   415/420 solved, 5 REJECTED (more than 2047 vars, the d_skip cases with vars up to 4000+). 0 !!! FAIL.
2. XOR phase only (`MODULE=solver20x CLS=SolverX`, compared by `sim/xor_check.py`):
   - SAT-labelled files: all UNKNOWN except the 5 REJECTED. 0 UNSAT (no critical case).
   - The reference uses exact detection + Gauss with the hardware caps: 8192 words with 1+k words per clause,
     non-fitting clauses skipped, at most 256 rows, vars < 512, nvars >= 512 skips the phase.
     It agrees with the hardware on all 415 instances, on both the UNSAT verdict (88 found UNSAT
     by both) and the row count.
   - The buffer boundary is exact: a clause fits if cstart+1+k <= 8192 with cstart starting at 0.
     tests/test_xorgauss.py's ref() starts at used=1, so it is 1 word more conservative. With that,
     6 overflow instances differ by one row (for example, the hardware also takes a final unit clause
     that fits exactly at word 8191). This is harmless but the reference should use used=0.
3. `tests/test_xorgauss.py 300` (Amaranth sim): bad 0, hw-unsat 85 of 300.
