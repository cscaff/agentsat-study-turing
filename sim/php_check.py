#!/usr/bin/env python3
"""Compare the pigeonhole pre-phase (solver21x: info bit 0x400000 = php unsat) with an
independent reference of the rules P and E, on the sim/gen_php.py / sim/gen_eo.py sets.
Rule E (phpcheck2 / solver23, only if P does not fire): exactly-one pigeons, odd count, every var
an even number of times -> UNSAT.  Files named p_* are arena-overflow padded (solver22+ XOVF path):
expected UNSAT iff the PHP/E or XOR reference fires, else REJECTED.

  ls $PWD/sim/gen/php/*.cnf | MODULE=solver21x CLS=SolverX sim/sim.sh --max-cycles 50000000 --files-from - > /tmp/p.log
  ~/venv/bin/python sim/php_check.py /tmp/p.log [--dir sim/gen/php]
  ~/venv/bin/python sim/php_check.py --ref-only [--dir ...]     # reference statistics only

Critical: hardware php-UNSAT on a SAT-labelled file.  Also reports every file where the hardware
and the reference disagree on "fires" (either direction).
"""
import argparse, glob, itertools, os, re, sys

PV, PK, PN = 352, 32, 32


def read(p):
    cls = []
    for l in open(p):
        if l[0] in "cp%":
            continue
        t = [int(x) for x in l.split()]
        if t:
            cls.append(t[:-1])
    return cls


def ref(cls):
    """Reference: returns (fires, npig, kk, clique S1, clique S2)."""
    bits = set()
    pigs, kk = [], 0
    for c in cls:
        if len(c) == 2 and all(l < 0 and -l < PV for l in c) and c[0] != c[1]:
            bits.add(frozenset((-c[0], -c[1])))
        if 3 <= len(c) <= PK and all(0 < l < PV for l in c) and len(pigs) < PN:  # dup vars allowed (119cf2a)
            if kk == 0:
                kk = len(c)
            if len(c) == kk:
                pigs.append(c)
    n = len(pigs)
    if n < 2:
        return False, n, kk, 0, 0

    def classes(part):
        if part == 0:
            return [[p] for p in range(kk)]
        return [[p, p + 1] if p + 1 < kk else [p] for p in range(0, kk, 2)]

    res = []
    for part in (0, 1):
        cl = classes(part)
        adj = {u: set() for u in range(n)}
        for u, v in itertools.combinations(range(n), 2):
            if all(pigs[u][p] != pigs[v][q] and frozenset((pigs[u][p], pigs[v][q])) in bits
                   for c in cl for p in c for q in c):
                adj[u].add(v); adj[v].add(u)
        cand, size = set(range(n)), 0
        while cand:                      # greedy: most neighbours in cand, ties -> lowest index
            best = max(sorted(cand), key=lambda w: (len(adj[w] & cand), -w))
            size += 1
            cand &= adj[best]
        # certificate check: the greedy set must be a clique (always true by construction)
        res.append(size)
        if size > len(cl):
            return True, n, kk, res[0], size if part else 0
    # rule E (only if rule P did not fire): exactly-one pigeons (all position pairs distinct vars
    # with a binary) form XOR(vars)=1 rows; odd count and every var even -> 0 = 1
    eo = [pg for pg in pigs if all(pg[p] != pg[q] and frozenset((pg[p], pg[q])) in bits
                                   for p in range(kk) for q in range(p + 1, kk))]
    occ = {}
    for pg in eo:
        for v in pg:
            occ[v] = occ.get(v, 0) + 1
    if len(eo) % 2 == 1 and all(c % 2 == 0 for c in occ.values()):
        return True, n, kk, res[0], res[1]
    return False, n, kk, res[0], res[1]


ap = argparse.ArgumentParser()
ap.add_argument("log", nargs="?")
ap.add_argument("--dir", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen", "php"))
ap.add_argument("--ref-only", action="store_true")
a = ap.parse_args()
hw = {}
if a.log:
    for l in open(a.log):
        m = re.match(r"(\S+\.cnf) result=(\S+) .*info=(\d+)", l)
        if m:
            hw[os.path.basename(m.group(1))] = (m.group(2), int(m.group(3)))
stats, crit, dis, n = {}, 0, 0, 0
for p in sorted(glob.glob(os.path.join(a.dir, "*.cnf"))):
    b = os.path.basename(p)
    lab = b.rsplit("_", 1)[1][:-4]
    cat = b.split("_")[0] + "_" + b.split("_")[1]
    fires, npig, kk, c1, c2 = ref(read(p))
    padded = b.startswith("p_")       # gen_eo.py overflow-padded files: XOVF path, info not set
    if padded:
        X = {}
        exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "xor_check.py")).read()
             .split("hw={}")[0], X)
        fires = fires or X["ref"](*X["read"](p))[0]
    if fires and lab == "SAT":
        print("!!! REFERENCE FIRES ON SAT", b)
    stats.setdefault((cat, lab), [0, 0])[fires] += 1
    if a.ref_only:
        continue
    n += 1
    r, info = hw.get(b, ("MISSING", 0))
    if padded and r == "UNSAT" and lab == "SAT":
        pass  # counted as critical below
    if padded and r not in ("UNSAT", "REJECTED"):
        print("padded file did not overflow?", b, r)
    hfire = r == "UNSAT" and (padded or bool(info & 0x400000))
    if r == "UNSAT" and lab == "SAT":
        crit += 1; print("!!! CRITICAL: UNSAT on SAT-labelled", b, hex(info))
    if r not in ("UNSAT", "UNKNOWN", "GIVEUP", "REJECTED"):
        print("odd result", b, r, hex(info))
    if hfire != fires and (r != "REJECTED" or padded):
        dis += 1
        print("DISAGREE", b, lab, "hw", r, hex(info), "ref fires" if fires else "ref no",
              f"npig={npig} kk={kk} clq1={c1} clq2={c2}")
for (cat, lab), (no, yes) in sorted(stats.items()):
    print(f"  {cat:10s} {lab:5s} reference fires {yes}/{no + yes}")
if not a.ref_only:
    print(f"{n} files, critical={crit}, disagreements={dis}")
