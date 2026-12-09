# Pigeonhole pre-phase test results (2026-12-08 on md5 3c4990bf and b72e324; rerun 2026-12-09 on final 119cf2a: same results, 0 disagreements on both sets)

Test set: `sim/gen_php.py` (seed 1). 300 CNFs: 169 SAT, 131 UNSAT (pysat labels). Var numbering is
randomly permuted in every file. 140 adversarial files, 45 noisy files, 10 stale-state pairs.

1. Full solver21 (`SIM_GEN=... run_tests.py -j 3 --module solver21 files sim/gen/php/*.cnf`):
   300/300 solved, 0 !!! FAIL.
2. Pre-phase only (`MODULE=solver21x CLS=SolverX sim.sh --files-from`, file order kept, so each
   stale pair runs a-then-b in one process). `sim/php_check.py`:
   - 0 UNSAT on SAT-labelled files.
   - The hardware fires on 102 files. That is exactly the independent reference's set, with
     0 disagreements in either direction.
   - The reference fires on 0 of 169 SAT files. The reference fires on 102 of 131 UNSAT files,
     including PHP S1 24/25, S2 18/18 and colouring 19/20.
   - It never fires on adversarial or unsupported UNSAT cases: dupvar, shuffled positions,
     decoys, or pigeons of length 2.
3. Review of phpcheck.py: I found no soundness hole. The rule only fires with an exact certificate.
   - sign and range use the full value;
   - ternary clauses and (-a v -a) set no bit;
   - shared vars remove the pair;
   - S2 checks all 4 cross pairs;
   - the greedy set is a clique;
   - the matrix address stays at or below 3871.
   Fragility: the matrix is cleared only during solver CLEAR, which lasts 2*NV = 4096 cycles = MTD.
   A shorter CLEAR would leave stale bits from the previous instance. The s_stale pairs catch that.

## Overflow path (solver22, 2026-12-09): `sim/gen_pad.py` + `sim/pad_check.py`
Both sets were padded with 12K-25K tautological filler clauses. The fillers have length 4 or 9 and
are placed before, after, or interleaved with the real clauses. That gives 720 files.
- solver21: all 720 REJECTED, so every file overflows the arena.
- solver22: 0 critical (no SAT-labelled file came back UNSAT). The result matched the XOR/PHP
  reference on all 720 files:
  - UNSAT on 51 XOR-set files and 104 PHP-set files;
  - REJECTED on the other 104 UNSAT-labelled files and on all 461 SAT-labelled files.

## Rule E (exactly-one parity), solver23 at 4f10c7e (2026-12-09): `sim/gen_eo.py`
php_check.py now includes rule E, written independently, run only if rule P does not fire.
`p_*` files are overflow-padded copies, checked against the XOR or PHP/E reference.
The E set has 224 files, 163 SAT and 61 UNSAT. It is built from perfect matchings on K_n and
on 4/6-regular circulants, odd n (UNSAT) and even n. Adversarial variants: one AMO binary missing,
an escape var, a dropped var, an extra vertex clause (a duplicate or with fresh vars), a repeated
var, a positive or ternary clause in place of a binary, (-x v -x) clauses, +512/+1024 aliases,
more than 32 vertices, shuffled literals, and noise.
The reference fires on 0 of 163 SAT files and on 38 of 61 UNSAT files.
- solver23x (private build) on the E set: 0 critical, 0 disagreements. The padded copies take the
  overflow path and give UNSAT exactly where the reference fires.
- solver23x on the PHP set: 0 critical, 0 disagreements. On the XOR set: 0 critical,
  0 disagreements, 88 by both, row counts identical.
- solver23 full on the PHP set: 300/300 solved, 0 !!! FAIL.
- Review of rule E in phpcheck2.py:
  - all p<q pairs are checked and a repeated var kills EO;
  - parity is kept on the matrix diagonal, which binaries never set (a != b), cleared by CLEAR;
  - eo and neo are reset at go;
  - all vars 1..351 are scanned.
  Sound.
