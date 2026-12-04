#!/usr/bin/env python3
"""Run the model over the benchmark set and estimate PAR-2.

  python3 model/run.py [--mhz 50] [--limit 200] [-j 3] [--wall 300] [--filter RE]
                       [--tag NAME] [--record "description"] -- [cdcl options]

Instances: /srv/instances/*.cnf.xz, decompressed once into /tmp/model/cnf.
Budget per instance = limit * MHz cycles. Unsolved (UNKNOWN/GIVEUP/REJECTED/WALL) = 2*limit.
SAT models are checked by the binary (model=ok); UNSAT/SAT are cross-checked against
sim/expected.json. Per-instance lines go to /tmp/model/results/<tag>.txt.
--record appends a row to model/RESULTS.md.
"""
import argparse, glob, json, lzma, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ap = argparse.ArgumentParser()
ap.add_argument("--mhz", type=float, default=50)
ap.add_argument("--limit", type=float, default=200)
ap.add_argument("-j", type=int, default=3)
ap.add_argument("--wall", type=float, default=300, help="wall-clock cap per instance (s)")
ap.add_argument("--filter", default="")
ap.add_argument("--tag", default="")
ap.add_argument("--record", default="")
ap.add_argument("--bin", default="/tmp/model/cdcl")
ap.add_argument("--seeds", default="0", help="comma list; !=0 shuffles clause/literal order")
ap.add_argument("--cand", action="store_true",
                help="only the 19 'candidate' instances (known answer or ever solved); the rest "
                     "are counted as unsolved in the full-set PAR-2 estimate")
ap.add_argument("--cnfdir", default="/tmp/model/cnf")
ap.add_argument("opts", nargs=argparse.REMAINDER)
a = ap.parse_args()
opts = [o for o in a.opts if o != "--"]
tag = a.tag or (re.sub(r"[^\w.=-]+", "_", " ".join(opts)).strip("_") or "baseline")

CAND = set("""MRB0-017 MRB0-018 MRB0-034 MRB0-040 MRB0-047 MRB0-049 MRB0-052 MRB0-058 MRB0-059
MRB0-061 MRB0-062 MRB0-066 MRB0-083 MRB0-100 MRB0-102 MRB0-195 MRB0-196 MRB1-7c20b454847c
MRB1-e234484c7f5f""".split())
NFULL = 70
seeds = [int(x) for x in a.seeds.split(",")]
os.makedirs(a.cnfdir, exist_ok=True)
insts = []
for xz in sorted(glob.glob("/srv/instances/*.cnf.xz")):
    if a.filter and not re.search(a.filter, xz):
        continue
    if a.cand and os.path.basename(xz)[:-7] not in CAND:
        continue
    cnf = os.path.join(a.cnfdir, os.path.basename(xz)[:-3])
    if not os.path.exists(cnf):
        with lzma.open(xz, "rb") as fi, open(cnf + ".tmp", "wb") as fo:
            fo.write(fi.read())
        os.rename(cnf + ".tmp", cnf)
    insts.append((xz, cnf))
expected = json.load(open(os.path.join(ROOT, "sim/expected.json")))
budget = a.limit * a.mhz * 1e6


def run(item):
    xz, cnf, seed = item
    cmd = [a.bin, *opts, "--seed", str(seed), "--max-cycles", str(budget), "--wall", str(a.wall), cnf]
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=a.wall + 60).stdout.strip()
    except subprocess.TimeoutExpired:
        out = os.path.basename(cnf) + " result=WALL cycles=0"
    return xz, out or os.path.basename(cnf) + " result=CRASH cycles=0"


t0 = time.time()
rows, par2, nsat, nunsat, wrong, nwall = [], 0.0, 0, 0, [], 0
os.makedirs("/tmp/model/results", exist_ok=True)
with ThreadPoolExecutor(a.j) as ex, open(f"/tmp/model/results/{tag}{'.cand' if a.cand else ''}{'.s' + a.seeds if a.seeds != '0' else ''}.txt", "w") as log:
    for xz, out in ex.map(run, [(x, c, sd) for x, c in insts for sd in seeds]):
        log.write(out + "\n"); log.flush()
        kv = dict(t.split("=", 1) for t in out.split()[1:] if "=" in t)
        res, cyc = kv.get("result"), float(kv.get("cycles", 0))
        exp = expected.get(xz, "UNKNOWN")
        if res in ("SAT", "UNSAT"):
            if kv.get("model") == "BAD" or (exp in ("SAT", "UNSAT") and exp != res):
                wrong.append(f"{os.path.basename(xz)} got {res} exp {exp} model={kv.get('model')}")
            t = cyc / (a.mhz * 1e6)
            par2 += t if t <= a.limit else 2 * a.limit
            nsat += res == "SAT"; nunsat += res == "UNSAT"
        else:
            par2 += 2 * a.limit
            nwall += res in ("WALL", "CRASH")
ns = len(seeds)
n = len(insts)
nsat, nunsat, par2 = nsat / ns, nunsat / ns, par2 / ns          # per-seed averages
full = (par2 + 2 * a.limit * (NFULL - n)) / NFULL if a.cand else par2 / n
summ = (f"{tag}: solved {nsat + nunsat:g}/{n} (SAT {nsat:g}, UNSAT {nunsat:g}) PAR-2 {full:.1f} s"
        f" (subset sum {par2:.0f}, {ns} seeds) wallcapped={nwall} wall={time.time() - t0:.0f}s")
print(summ)
for w in wrong:
    print("!!! WRONG", w)
if a.record:
    with open(os.path.join(ROOT, "model/RESULTS.md"), "a") as f:
        f.write(f"| {a.record} | `{' '.join(opts)}` | {nsat + nunsat:g}/{n} | {nsat:g}/{nunsat:g} | {full:.1f} |"
                f"{' WRONG' if wrong else ''}{' wallcapped=%d' % nwall if nwall else ''}\n")
