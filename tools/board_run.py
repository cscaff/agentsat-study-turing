"""Run instances on a real board through the register map, with a long time limit.

    BOARD_INSTANCES="MRB0-047 MRB0-083" BOARD_LIMIT=1000 mrg run tools/board_run.py
    BOARD_SOLVER=solver18 ... builds solver18.py instead of solver.py.
    BOARD_EXTRA="xorgauss.py solver20.py" extra files staged next to it (default xorgauss.py).
    BOARD_REV=<commit> takes design.py and the solver file from that commit (default: working tree).
    BOARD_CLS=SolverX makes design.py use that class from the solver file (it imports `Solver`).
    BOARD_TIMING_MHZ=80 sets the P&R timing target (default: the clock, as on the site).
    BOARD_MHZ=78 sets the design clock (default 75 MHz; BOARD_CLK=<Hz> also works).
    (or: python tools/board_run.py [--limit S] MRB0-047 /path/x.cnf ...)

Builds design.py + solver.py at 75 MHz with the solve-cycle counter (as the site does),
then per instance: ABORT, wait idle, sizes, LOAD stream, START, poll until DONE/REJECTED
or the cycle counter reaches limit * achieved clock (then ABORT = TIMEOUT). SAT models
are read via MODEL_WINDOW and checked on the host. One line per instance. The board is
always released in a finally block. Names without a path resolve to /srv/instances/<name>.cnf.xz.
"""
import lzma
import os
import sys
import time

import manhattan_reasoning_gym as mrg

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CLK = (int(float(os.environ["BOARD_MHZ"]) * 1e6) if os.environ.get("BOARD_MHZ")
       else int(os.environ.get("BOARD_CLK", "75000000")))
W = 4  # byte address per word
CTRL, STATUS, RESULT, NVARS, NCLAUSES, NLITS, LOAD, MODEL = (i * W for i in range(8))
CYC_LO, CYC_HI, INFO = 10 * W, 11 * W, 15 * W
WINDOW = 256 * W

DESIGN = os.path.join(ROOT, "design.py")
if os.environ.get("BOARD_SOLVER"):  # e.g. solver18: stage design.py + solverN.py as solver.py
    import shutil
    stage = os.path.join(ROOT, "build", "board_stage_" + os.environ["BOARD_SOLVER"])
    os.makedirs(stage, exist_ok=True)
    # extra source files the solver imports (v20: xorgauss.py; debug variants also need their base)
    EXTRA = [x for x in os.environ.get("BOARD_EXTRA", "xorgauss.py").split() if x]
    rev = os.environ.get("BOARD_REV")  # pin sources to a git commit instead of the working tree
    if rev:
        import subprocess
        for src, dst in (("design.py", "design.py"), (os.environ["BOARD_SOLVER"] + ".py", "solver.py"),
                         *((x, x) for x in EXTRA)):
            data = subprocess.run(["git", "-C", ROOT, "show", f"{rev}:{src}"], check=True,
                                  capture_output=True).stdout
            open(os.path.join(stage, dst), "wb").write(data)
    else:
        shutil.copy(DESIGN, stage)
        shutil.copy(os.path.join(ROOT, os.environ["BOARD_SOLVER"] + ".py"), os.path.join(stage, "solver.py"))
        for x in EXTRA:
            shutil.copy(os.path.join(ROOT, x), os.path.join(stage, x))
    cls = os.environ.get("BOARD_CLS")  # e.g. SolverX: design.py imports `Solver`, so alias it
    if cls:
        with open(os.path.join(stage, "solver.py"), "a") as f:
            f.write(f"\n\nSolver = {cls}  # added by board_run (BOARD_CLS)\n")
    DESIGN = os.path.join(stage, "design.py")
# one build folder per solver/clock, so switching back and forth reuses builds
BUILD_DIR = os.path.join(ROOT, "build", f"board_run_{os.environ.get('BOARD_SOLVER', 'solver')}_{CLK // 1000000}")
TT = float(os.environ["BOARD_TIMING_MHZ"]) if os.environ.get("BOARD_TIMING_MHZ") else None
if TT:
    BUILD_DIR += f"_tt{TT:g}"
app = mrg.App("board_run", design=DESIGN, sys_clk_freq=CLK, solve_cycle_counter=True, build_dir=BUILD_DIR,
              timing_target_mhz=TT)


def read_cnf(path):
    op = lzma.open if path.endswith(".xz") else open
    nv, cls, cur = 0, [], []
    with op(path, "rt") as f:
        for line in f:
            t = line.split()
            if not t or t[0] == "c":
                continue
            if t[0] == "%":
                break
            if t[0] == "p":
                nv = int(t[2])
                continue
            for x in map(int, t):
                if x:
                    cur.append(x)
                else:
                    cls.append(cur)
                    cur = []
    if cur:
        cls.append(cur)
    return nv, cls


def s32(x):
    return x - (1 << 32) if x & 0x80000000 else x


def wait_idle(timeout=10.0):
    t = time.time()
    while app.read(STATUS) & 7:
        if time.time() - t > timeout:
            raise RuntimeError("design not idle after ABORT")


def run_one(path, limit_s, hz):
    name = os.path.basename(path).replace(".cnf.xz", "").replace(".cnf", "")
    nv, cls = read_cnf(path)
    app.write(CTRL, 2)  # ABORT
    wait_idle()
    stream = [w & 0xFFFFFFFF for c in cls for w in c + [0]]
    app.write(NVARS, nv)
    app.write(NCLAUSES, len(cls))
    app.write(NLITS, sum(map(len, cls)))
    for i in range(0, len(stream), 4096):
        app.write(LOAD, stream[i:i + 4096], fixed_address=True)
    app.write(CTRL, 1)  # START
    t0 = time.time()
    cap = int(limit_s * hz)
    while True:
        st = app.read(STATUS)
        if st & 6:
            break
        if app.solve_cycles() >= cap:
            app.write(CTRL, 2)
            break
        time.sleep(0.05 if time.time() - t0 < 5 else 0.5)
    cycles = app.solve_cycles()
    if st & 4:
        res, model = "REJECTED", "-"
    elif not st & 2:
        res, model = "TIMEOUT", "-"
    else:
        r = app.read(RESULT)
        res = {0: "UNKNOWN", 1: "SAT", 2: "UNSAT"}.get(r, f"BAD{r}")
        model = "-"
        if r == 1:
            lits = []
            while len(lits) < nv:
                n = min(256, nv - len(lits))
                got = app.read(WINDOW, n)
                lits += [s32(x) for x in ([got] if n == 1 else got)]
            ok = sorted(abs(l) for l in lits) == list(range(1, nv + 1))
            val = set(lits)
            ok = ok and all(any(l in val for l in c) for c in cls)
            model = "ok" if ok else "BAD"
    info = app.read(INFO)
    print(f"{name} result={res} cycles={cycles} seconds={cycles / hz:.3f} model={model} info={info}",
          flush=True)


@app.local_entrypoint()
def main(argv=None):
    if argv is None:
        argv = os.environ.get("BOARD_INSTANCES", "").split()
    limit = float(os.environ.get("BOARD_LIMIT", "1000"))
    if "--limit" in argv:
        i = argv.index("--limit")
        limit = float(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    paths = [a if os.sep in a or a.endswith(".cnf") else f"/srv/instances/{a}.cnf.xz" for a in argv]
    try:
        assert app.read(8 * W) == 0x46505341, "bad MAGIC"  # also programs the board if needed
        hz = getattr(app, "design_clock_hz", None) or CLK
        print(f"board: session={app.session_id} design_clock_hz={hz} counter={app.has_solve_cycle_counter} "
              f"limit={limit}s", flush=True)
        for p in paths:
            try:
                run_one(p, limit, hz)
            except ConnectionError as e:  # board link gone: end this session (caller may retry)
                print(f"{os.path.basename(p)} result=ERROR {type(e).__name__}: {e}", flush=True)
                raise
            except Exception as e:  # keep going with the next instance
                print(f"{os.path.basename(p)} result=ERROR {type(e).__name__}: {e}", flush=True)
        app.write(CTRL, 2)
    finally:
        print("board: released", app.release(), flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
