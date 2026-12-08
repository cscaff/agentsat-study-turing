#!/usr/bin/env python3
"""Test the Solver in Verilator against pysat.

  run_tests.py random [-n 300] [--seed 1] [--max-cycles N] [-j 4] [--repeat]
      Random/edge-case CNFs (written to sim/gen/), true answers from pysat.
  run_tests.py bench [--max-cycles N] [-j 4] [--filter MRB0-0*] [--repeat]
      The /srv/instances benchmark, checked against sim/expected.json.
  run_tests.py expected [--timeout 60] [-j 4]
      (Re)compute sim/expected.json with pysat CaDiCaL (keeps already known answers).
  run_tests.py files a.cnf b.cnf.xz ...   run given files, check against pysat (60s limit).

Common: --module/--cls pick a Solver variant (default solver.Solver).
Exit status 1 on any WRONG answer (UNSAT on a SAT instance, SAT on an UNSAT one,
bad model) or protocol error; UNKNOWN/TIMEOUT/REJECTED are only reported.
"""
import argparse, fnmatch, glob, json, lzma, os, random, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

SIM = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(SIM)
GEN = os.environ.get("SIM_GEN") or os.path.join(SIM, "gen")   # SIM_GEN: private dir for parallel runs
EXPECTED = os.path.join(SIM, "expected.json")
BENCH = "/srv/instances"


# ---------------------------------------------------------------- CNF utilities
def read_cnf(path):
    op = lzma.open if path.endswith(".xz") else open
    nv, cls, cur = 0, [], []
    with op(path, "rt") as f:
        for line in f:
            t = line.split()
            if not t or t[0] in ("c", "%"):
                if t and t[0] == "%":
                    break
                continue
            if t[0] == "p":
                nv = int(t[2])
                continue
            for x in map(int, t):
                if x == 0:
                    cls.append(cur)
                    cur = []
                else:
                    cur.append(x)
    if cur:
        cls.append(cur)
    return nv, cls


def write_cnf(path, nv, cls, comment=""):
    with open(path, "w") as f:
        if comment:
            f.write(f"c {comment}\n")
        f.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")


def pysat_solve(nv, cls):
    from pysat.solvers import Solver as PS
    if any(len(c) == 0 for c in cls):
        return "UNSAT"
    with PS(name="cadical153", bootstrap_with=cls) as s:
        return "SAT" if s.solve() else "UNSAT"


# ---------------------------------------------------------------- generators
def rand_clause(rng, nv, k, dup=0.0, taut=0.0):
    vs = rng.sample(range(1, nv + 1), min(k, nv))
    c = [v if rng.random() < 0.5 else -v for v in vs]
    if dup and rng.random() < dup:
        c.insert(rng.randrange(len(c) + 1), rng.choice(c))
    if taut and rng.random() < taut:
        x = rng.choice(c)
        c.insert(rng.randrange(len(c) + 1), -x)
    return c


def planted(rng, nv, m, k):
    sol = {v: rng.random() < 0.5 for v in range(1, nv + 1)}
    out = []
    while len(out) < m:
        c = rand_clause(rng, nv, k)
        if any((l > 0) == sol[abs(l)] for l in c):
            out.append(c)
    return out


def php(p, h):  # p pigeons, h holes: UNSAT if p > h
    var = lambda i, j: i * h + j + 1
    cls = [[var(i, j) for j in range(h)] for i in range(p)]
    for j in range(h):
        for a in range(p):
            for b in range(a + 1, p):
                cls.append([-var(a, j), -var(b, j)])
    return p * h, cls


def gen_random(n, seed):
    rng = random.Random(seed)
    os.makedirs(GEN, exist_ok=True)
    for f in glob.glob(os.path.join(GEN, "*.cnf")):
        os.remove(f)
    insts = []  # (name, nv, cls)
    # fixed edge cases
    insts += [
        ("edge_unit_pos", 1, [[1]]),
        ("edge_unit_neg", 1, [[-1]]),
        ("edge_x_notx", 1, [[1], [-1]]),
        ("edge_x_notx_more_vars", 5, [[3], [1, 2], [-3]]),
        ("edge_no_clauses", 4, []),
        ("edge_unused_vars", 50, [[1, -2], [2, 3], [-1, -3]]),
        ("edge_dup_unit", 2, [[1, 1, 1], [-1, 2], [-2, -2]]),
        ("edge_taut_only", 3, [[1, -1], [2, -2, 3]]),
        ("edge_long_clause", 200, [list(range(1, 184))] + [[-v] for v in range(1, 183)]),
        ("edge_long_clause_unsat", 183, [list(range(1, 184))] + [[-v] for v in range(1, 184)]),
        ("edge_chain_impl", 100, [[1]] + [[-v, v + 1] for v in range(1, 100)] + [[-100]]),
        ("edge_chain_impl_sat", 100, [[1]] + [[-v, v + 1] for v in range(1, 100)]),
        ("edge_xor_chain_unsat", 3, [[1, 2], [-1, -2], [2, 3], [-2, -3], [1, 3], [-1, -3]]),
        ("edge_empty_clause", 2, [[1, 2], []]),
    ]
    for p, h in [(3, 2), (4, 3), (5, 4), (6, 5), (4, 4), (6, 6)]:
        nv, cls = php(p, h)
        insts.append((f"php_{p}_{h}", nv, cls))
    kinds = ["3sat", "3sat", "3sat", "3sat_dup", "2sat", "mixed", "planted", "small", "long"]
    for i in range(n):
        kind = kinds[i % len(kinds)]
        if kind.startswith("3sat"):
            nv = rng.randint(20, 200)
            m = max(1, round(nv * rng.uniform(4.0, 4.5)))
            d = 0.15 if kind == "3sat_dup" else 0.0
            cls = [rand_clause(rng, nv, 3, dup=d, taut=d / 2) for _ in range(m)]
        elif kind == "2sat":
            nv = rng.randint(10, 300)
            cls = [rand_clause(rng, nv, 2, dup=0.05) for _ in range(round(nv * rng.uniform(0.7, 1.2)))]
        elif kind == "mixed":
            nv = rng.randint(20, 150)
            cls = [rand_clause(rng, nv, rng.choice([1, 2, 2, 3, 3, 3, 4, 5, 7]), dup=0.05, taut=0.02)
                   for _ in range(round(nv * rng.uniform(2.0, 3.5)))]
            cls = [c for c in cls if len(c) > 1 or rng.random() < 0.3]
        elif kind == "planted":
            nv = rng.randint(50, 250)
            cls = planted(rng, nv, round(nv * rng.uniform(4.3, 6.0)), 3)
        elif kind == "small":
            nv = rng.randint(1, 8)
            cls = [rand_clause(rng, nv, rng.randint(1, min(3, nv)), dup=0.1, taut=0.05)
                   for _ in range(rng.randint(1, 30))]
        else:  # long clauses mixed with 3-clauses
            nv = rng.randint(100, 250)
            cls = [rand_clause(rng, nv, rng.choice([3, 3, 3, rng.randint(20, min(183, nv))]))
                   for _ in range(round(nv * 3.5))]
        insts.append((f"r{i:04d}_{kind}", nv, cls))
    manifest = {}
    for name, nv, cls in insts:
        path = os.path.join(GEN, name + ".cnf")
        write_cnf(path, nv, cls, f"seed={seed}")
        manifest[path] = pysat_solve(nv, cls)
    with open(os.path.join(GEN, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=0)
    return manifest


# ---------------------------------------------------------------- running the sim
LINE = re.compile(r"^(\S+) result=(\S+) cycles=(\d+) model=(\S+) info=(\d+) idle=(\d+) load=(\d+)(.*)$")


def build(a):
    env = dict(os.environ, MODULE=a.module, CLS=a.cls)
    r = subprocess.run([os.path.join(SIM, "sim.sh"), "--build-only"], env=env)
    if r.returncode:
        sys.exit("build failed")
    return os.path.join(SIM, "build", f"{a.module}.{a.cls}", "Vsolver")


def run_sim(a, files):
    """Run files through the sim in a.j parallel processes. Returns {path: dict}."""
    binary = build(a)
    opts = ["--max-cycles", str(a.max_cycles)] + (["--repeat", "2"] if a.repeat else [])
    # largest first, round-robin over workers
    files = sorted(files, key=lambda p: -os.path.getsize(p))
    chunks = [files[i::a.j] for i in range(a.j)]
    byname = {os.path.basename(p): p for p in files}

    def worker(chunk):
        if not chunk:
            return "", 0
        cmd = [binary] + opts + ["--files-from", "-"]
        try:
            r = subprocess.run(cmd, input="\n".join(chunk), capture_output=True, text=True)
        except OSError:  # binary not runnable on the host: go through docker
            cmd = [os.path.join(SIM, "sim.sh")] + opts + chunk
            r = subprocess.run(cmd, capture_output=True, text=True,
                               env=dict(os.environ, MODULE=a.module, CLS=a.cls))
        if r.returncode not in (0, 1, 2):
            print(f"sim worker exit {r.returncode}: {r.stderr[-500:]}", file=sys.stderr)
        m = re.search(r"sim: (\d+) cycles", r.stderr)
        return r.stdout, int(m.group(1)) if m else 0

    t0 = time.time()
    res, total = {}, 0
    with ThreadPoolExecutor(a.j) as ex:
        for out, cyc in ex.map(worker, chunks):
            total += cyc
            for line in out.splitlines():
                m = LINE.match(line)
                if not m:
                    if line.strip():
                        print("  ?", line)
                    continue
                path = byname[m.group(1)]
                d = dict(result=m.group(2), cycles=int(m.group(3)), model=m.group(4), info=int(m.group(5)),
                         idle=int(m.group(6)), extra=m.group(8).strip())
                if path in res:  # repeat run
                    res[path]["extra"] += " " + d["extra"]
                    res[path]["run2"] = (d["result"], d["cycles"])
                else:
                    res[path] = d
    dt = time.time() - t0
    print(f"sim: {len(files)} instances, {total} cycles, {dt:.1f}s wall, "
          f"{total / max(dt, 1e-9) / 1e6:.2f} Mcycles/s aggregate over {a.j} procs")
    return res


def check(res, expected, verbose):
    """Compare sim results to expected answers. Returns number of failures."""
    fails = 0
    counts = {}
    slow = []
    for path, d in sorted(res.items()):
        exp = expected.get(path, "?")
        r = d["result"]
        counts[r] = counts.get(r, 0) + 1
        bad = []
        if r == "UNSAT" and exp == "SAT":
            bad.append("WRONG UNSAT (instance is SAT)")
        if r == "SAT" and exp == "UNSAT":
            bad.append("WRONG SAT (instance is UNSAT)")
        if d["model"] == "BAD":
            bad.append("BAD MODEL")
        if r in ("IDLE_TIMEOUT", "BADRESULT", "LOAD_STALL", "READ_ERROR"):
            bad.append("PROTOCOL " + r)
        if "IDLE_SLOW" in d["extra"]:
            slow.append(d["idle"])
        if "run2" in d:  # same result, cycles within 0.1% (the site's tolerance)
            r2, c2 = d["run2"]
            if r2 != r or abs(c2 - d["cycles"]) > 0.001 * max(c2, d["cycles"]):
                bad.append(f"NOT REPRODUCIBLE (run2 {r2} {c2})")
        if bad:
            fails += 1
            print(f"!!! FAIL {os.path.basename(path)}: {', '.join(bad)} | got {r} expected {exp} "
                  f"cycles={d['cycles']} info={d['info']} {d['extra']}")
        elif verbose:
            print(f"    {os.path.basename(path)}: {r} (expected {exp}) cycles={d['cycles']} info={d['info']} {d['extra']}")
    if slow:
        fails += 1
        print(f"!!! FAIL abort: idle took >1000 cycles after abort before {len(slow)} instances "
              f"(max {max(slow)} cycles; the rules require <=1000)")
    print("results:", ", ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    return fails


def caps_note(a, sizes):
    """Warn about instances over the class's declared capacity (still simulated)."""
    try:
        sys.path.insert(0, ROOT)
        import importlib
        cls = getattr(importlib.import_module(a.module), a.cls)
        caps = (cls.max_vars, cls.max_clauses, cls.max_lits)
    except Exception as e:  # noqa
        return
    over = [p for p, s in sizes.items() if any(x > c for x, c in zip(s, caps))]
    if over:
        print(f"note: {len(over)}/{len(sizes)} instances exceed declared caps {caps} "
              f"(the real shell would reject them; simulated anyway)")
    return set(over)


def solved_summary(res, sizes, over):
    solved = [(p, d) for p, d in res.items() if d["result"] in ("SAT", "UNSAT")]
    cyc = sorted(d["cycles"] for _, d in solved)
    print(f"solved {len(solved)}/{len(res)}", end="")
    if over is not None:
        print(f" (within caps: {sum(1 for p, _ in solved if p not in over)}/{len(res) - len(over)})", end="")
    if cyc:
        print(f"; cycles median {cyc[len(cyc) // 2]}, max {cyc[-1]}, total {sum(cyc)}", end="")
    print()


# ---------------------------------------------------------------- expected cache
def _solve_file(path, timeout):
    code = ("import sys,json;sys.path.insert(0,%r);from run_tests import read_cnf,pysat_solve;"
            "nv,c=read_cnf(%r);print(pysat_solve(nv,c))") % (SIM, path)
    try:
        r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, timeout=timeout)
        return r.stdout.strip() or "ERROR"
    except subprocess.TimeoutExpired:
        return "UNKNOWN"


def load_expected():
    if os.path.exists(EXPECTED):
        with open(EXPECTED) as f:
            return json.load(f)
    return {}


def compute_expected(a):
    exp = load_expected()
    todo = [p for p in sorted(glob.glob(os.path.join(BENCH, "*.cnf*"))) if exp.get(p) not in ("SAT", "UNSAT")]
    print(f"expected: {len(todo)} instances to solve with timeout {a.timeout}s", flush=True)
    with ThreadPoolExecutor(a.j) as ex:
        for p, r in zip(todo, ex.map(lambda p: _solve_file(p, a.timeout), todo)):
            exp[p] = r
            print(f"  {os.path.basename(p)}: {r}", flush=True)
            with open(EXPECTED + ".tmp", "w") as f:
                json.dump(exp, f, indent=0, sort_keys=True)
            os.replace(EXPECTED + ".tmp", EXPECTED)
    vals = list(exp.values())
    print(f"expected: SAT={vals.count('SAT')} UNSAT={vals.count('UNSAT')} UNKNOWN={vals.count('UNKNOWN')}")


# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("mode", choices=["random", "bench", "expected", "files"])
    ap.add_argument("files", nargs="*")
    ap.add_argument("-n", type=int, default=300, help="random instances (plus fixed edge cases)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--max-cycles", type=int, default=None, help="default 2M random, 50M bench")
    ap.add_argument("-j", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--repeat", action="store_true", help="run everything twice, check cycle-exact reproducibility")
    ap.add_argument("--filter", default="*", help="glob on benchmark file names")
    ap.add_argument("--timeout", type=int, default=60, help="pysat time limit per instance (expected mode)")
    ap.add_argument("--module", default="solver")
    ap.add_argument("--cls", default="Solver")
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()

    if a.mode == "expected":
        return compute_expected(a)
    if a.mode == "random":
        a.max_cycles = a.max_cycles or 2_000_000
        t = time.time()
        expected = gen_random(a.n, a.seed)
        print(f"generated {len(expected)} instances in {GEN} ({time.time() - t:.1f}s): "
              f"SAT={list(expected.values()).count('SAT')} UNSAT={list(expected.values()).count('UNSAT')}")
        files = list(expected)
    elif a.mode == "bench":
        a.max_cycles = a.max_cycles or 50_000_000
        files = [p for p in sorted(glob.glob(os.path.join(BENCH, "*.cnf*")))
                 if fnmatch.fnmatch(os.path.basename(p), a.filter)]
        expected = load_expected()
        unk = sum(1 for p in files if expected.get(p) not in ("SAT", "UNSAT"))
        if unk:
            print(f"note: {unk} instances without a known answer (run `run_tests.py expected`)")
    else:
        a.max_cycles = a.max_cycles or 50_000_000
        files = [os.path.abspath(p) for p in a.files]
        expected = {p: _solve_file(p, a.timeout) for p in files}
    sizes = {}
    for p in files:
        nv, cls = read_cnf(p)
        sizes[p] = (nv, len(cls), sum(map(len, cls)))
    over = caps_note(a, sizes)
    res = run_sim(a, files)
    fails = check(res, expected, a.verbose)
    for p in files:
        if p not in res:
            print(f"!!! FAIL {os.path.basename(p)}: no result line from sim")
            fails += 1
    solved_summary(res, sizes, over)
    if fails:
        print(f"!!! {fails} FAILURES")
    else:
        print("no wrong answers")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
