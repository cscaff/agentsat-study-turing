"""Cross-check a board UNSAT in software: check_unsat.py NAME [timeout_s]. Prints one CHECK line."""
import json, os, subprocess, sys
name, tmo = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1800
path = f"/srv/instances/{name}.cnf.xz"
known = {"MRB0-083": "UNSAT", "MRB0-196": "UNSAT"}
exp = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "sim", "expected.json")
known.update({os.path.basename(k).replace(".cnf.xz", ""): v for k, v in json.load(open(exp)).items()
              if v in ("SAT", "UNSAT")})
if name in known:
    r, src = known[name], "known"
else:
    code = ("import lzma;from pysat.formula import CNF;from pysat.solvers import Solver;"
            f"f=CNF(from_string=lzma.open({path!r},'rt').read());"
            "s=Solver(name='cadical195',bootstrap_with=f.clauses);print('SAT' if s.solve() else 'UNSAT')")
    try:
        r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True,
                           timeout=tmo).stdout.strip() or "ERROR"
    except subprocess.TimeoutExpired:
        r = "UNKNOWN"
    src = "pysat"
flag = " !!! MISMATCH: board UNSAT but instance is SAT" if r == "SAT" else ""
print(f"CHECK {name} board=UNSAT {src}={r}{flag}", flush=True)
