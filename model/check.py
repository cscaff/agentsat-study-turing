#!/usr/bin/env python3
"""Fuzz the model against pysat on random 3-SAT, for each heuristic variant.
   ~/venv/bin/python model/check.py [-n 100] [--bin /tmp/model/cdcl]"""
import argparse, random, subprocess, os
from pysat.solvers import Minisat22
ap = argparse.ArgumentParser()
ap.add_argument("-n", type=int, default=100)
ap.add_argument("--bin", default="/tmp/model/cdcl")
ap.add_argument("--dir", default="/tmp/model/chk")
a = ap.parse_args()
VARIANTS = ["", "--minimize local", "--minimize recursive", "--restart ema", "--restart none",
            "--restart switch --switch-first 100", "--decide vsids", "--phase target --rephase 50",
            "--phase false", "--bump learned", "--bump sorted", "--v2 --decide vsids --vsids-decay 0.9", "--arena 3000 --reduce-first 50 --reduce-inc 10 --protect-lbd 2",
            "--keep-frac 0.3 --reduce-first 100 --minimize recursive --decide vsids --restart switch --switch-first 50 --phase target --rephase 30"]
bad = 0
for i in range(a.n):
    r = random.Random(i); n = r.choice([20, 40, 60, 80]); m = int(n * r.uniform(3.8, 4.6))
    cls = [[v if r.random() < .5 else -v for v in r.sample(range(1, n + 1), 3)] for _ in range(m)]
    if i % 5 == 0: cls += [[r.choice([1, -1]) * r.randint(1, n)] for _ in range(2)]  # units
    fn = f"{a.dir}/f{i}.cnf"
    with open(fn, "w") as f:
        f.write(f"p cnf {n} {len(cls)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cls))
    s = Minisat22(bootstrap_with=cls); exp = "SAT" if s.solve() else "UNSAT"; s.delete()
    for v in VARIANTS:
        try: pr = subprocess.run([a.bin] + v.split() + ["--max-cycles", "1e9", fn], capture_output=True, text=True, timeout=20)
        except subprocess.TimeoutExpired:
            print("HANG", fn, v); bad += 1; continue
        out = pr.stdout
        res = out.split()[1].split("=")[1] if out.strip() else f"CRASH rc={pr.returncode}"
        if res not in (exp, "GIVEUP") or "model=BAD" in out:
            bad += 1; print("FAIL", fn, v, exp, out.strip()[:150])
print(f"{a.n} instances x {len(VARIANTS)} variants, {bad} failures")
