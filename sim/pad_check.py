#!/usr/bin/env python3
"""Check a solver22 sim log on sim/gen/pad/* (see gen_pad.py): SAT-labelled files must be
REJECTED (UNSAT = critical); UNSAT-labelled ones UNSAT exactly where the XOR or PHP reference
(same caps as the hardware) fires on the padded file, REJECTED otherwise."""
import glob, os, re, sys
D = os.path.dirname(os.path.abspath(__file__))
xs = open(os.path.join(D, "xor_check.py")).read().split("hw={}")[0]
ps = open(os.path.join(D, "php_check.py")).read().split("ap = argparse")[0]
X, P = {}, {}
exec(xs, X); exec(ps, P)
hw = {}   # usage: pad_check.py XOR_LOG PHP_LOG (one sim.sh run per subset)
for sub, log in (("xor", sys.argv[1]), ("php", sys.argv[2])):
    for l in open(log):
        m = re.match(r"(\S+\.cnf) result=(\S+)", l)
        if m:
            hw[sub + "/" + os.path.basename(m.group(1))] = m.group(2)
crit = bad = n = 0
cnt = {}
for p in sorted(glob.glob(os.path.join(D, "gen", "pad", "*", "*.cnf"))):
    key = os.path.relpath(p, os.path.join(D, "gen", "pad"))
    lab = p.rsplit("_", 1)[1][:-4]
    nv, cls = X["read"](p)
    xf = X["ref"](nv, cls)[0]
    pf = P["ref"](cls)[0]
    exp = "UNSAT" if (xf or pf) else "REJECTED"
    r = hw.get(key, "MISSING")
    n += 1
    cnt[(key.split("/")[0], lab, r)] = cnt.get((key.split("/")[0], lab, r), 0) + 1
    if lab == "SAT" and r == "UNSAT":
        crit += 1; print("!!! CRITICAL UNSAT on SAT", key)
    elif r != exp:
        bad += 1; print("MISMATCH", key, lab, "hw", r, "expected", exp, f"(xor {xf}, php {pf})")
for k, v in sorted(cnt.items()):
    print(" ", *k, v)
print(f"{n} files, critical={crit}, mismatches={bad}")
