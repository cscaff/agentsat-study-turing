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

## Testing
- tests/test_solver_small.py: Amaranth-sim brute-force check on tiny CNFs.
- sim/: Verilator harness (teammate `infra` building it) — see sim/README.md.

## Team
- lead: solver design. infra (teammate): Verilator harness + pysat expected results.

## Next steps
1. Verify on random + benchmark instances via Verilator; fix bugs; check Fmax/resources (mrg pnr).
2. Submit first correct version (submission-1).
3. Speed: pipelining BCP, faster clock, learned clause minimization, better restarts (glucose EMA).
