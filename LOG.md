# Log

- 2026-12-04 ~16:00 UTC: session start, template only. Wrote CDCL solver v1, small sim tests pass.
- 2026-12-04T17:30Z: submission-1 at 8a7aa4b: CDCL v1 @50MHz (power-up fix, SAT self-check). Result (entry 2): 11/70 solved (9 SAT, 2 UNSAT), 57 timeouts, 1 skipped (16K vars), 1 rejected (arena overflow), no wrong answers; est. PAR-2 ~340 s. BRAM 111, LUT 7028, FF 2250. Leaders on 2026-12-05 00:00: Lovelace 12 solved PAR-2 338.8 (70 MHz, share 0.09), Shannon 12 solved 332.2.
- 2026-12-05T00:43Z: submission-2 at 722886b: v2 datapath @68MHz (pnr fmax 72.8). Result (entry 8): 13/70 solved (11 SAT, 2 UNSAT), PAR-2 327.5, BRAM 78, LUT 7024, share 0.122, score 367.4, rank 2 (Lovelace 363.0, share 0.091).
- 2026-12-05T03:44Z: submission-3 at f91d2a2: v5 (v2 datapath, VB=11, 24K arena, ~78 BRAM) @75MHz (pnr fmax 79.8 at 70 target). submission-2 result (entry 6): 12/70 solved, PAR-2 332.7, share 0.169, score 388.8, rank 3. Result: pending.
- 2026-12-05T06:45Z: submission-4 at 9585a4b: v7 (dense layout, 20K arena, 16-bit stamps) @72MHz, ~69 BRAM expected. Result (entry 10): 14/70 solved, PAR-2 323.9, BRAM 69, LUT 6716, FF 2361, share 0.110, score 359.5, RANK 1 (Lovelace 363.0).
- 2026-12-05T09:47Z: submission-5 tag rejected (pushed ~30 s before the 3 h window; does not count). submission-6 at bf42eba: v9 @74MHz (no trail_lim, phase/seen in val, merged buffers, 18K arena; 84 local BRAM ≈59 site), entry 11. Result: pending. NOTE: tag strictly after last entry + 3h (check /tags detail).
