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

## Versions
- solver.py = v1 (submitted as submission-1, 50 MHz). 18-bit arena words, ~4100 cycles/conflict.
- solver2.py = v2: 36-bit arena words, 2-cycle visits, pipelined analysis. ~2200 cycles/conflict, Fmax 72 MHz.
- solver3.py = v3: 72-bit arena words (W0 = next0,next1,lit0,lit1,short|len/learned/lbd),
  3-literal original clauses in ONE word (no scan), 1-cycle watch visits. ~1640 cycles/conflict.
  To submit a version, copy it over solver.py (design.py imports `solver`).
- Bug history: v1 power-up started in IDLE without CLEAR → ld_c=0 → clause 0 aliased null pointer
  (bad models on first instance). Fixed: FSM powers up in CLEAR. All versions self-check SAT models
  (all vars assigned + every original clause satisfied) and answer UNKNOWN if the check fails.

## Testing
- sim/README.md: `sim/sim.sh`, `sim/run_tests.py random|bench|files --module solverN --cls Solver`.
- Profiling: dbg.py variants with `dbg_st` port (e.g. Solver3P) + `sim/prof.py out.txt solver3`.
- dbg.py also has debug-check variants of v1 (write guards, invariant checks).
- tests/test_solver_small.py: Amaranth-sim brute-force check on tiny CNFs.

## Team
- lead: hardware. `model` teammate: C++ algorithm model (model/) to rank heuristics by est. PAR-2.

## Next steps
1. v3: pnr/Fmax, bench correctness, then submit (copy to solver.py, set clock_hz).
2. Heuristics per model/RESULTS.md (minimization, restarts, ...). Faster bump/analysis. Clock.
