"""Turn a 'PROF i:n ...' line (from a dbg_st build) into a state profile."""
import sys, importlib
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.dirname(__import__('os').path.abspath(__file__))))
names = importlib.import_module(sys.argv[2] if len(sys.argv) > 2 else "solver")._STATES
line = [l for l in open(sys.argv[1]) if l.startswith("PROF")][-1].split()[1:]
c = {int(k): int(v) for k, v in (x.split(":") for x in line)}
tot = sum(c.values())
for k, v in sorted(c.items(), key=lambda x: -x[1])[:25]:
    print(f"{names[k]:10s} {v:12d} {100*v/tot:5.1f}%")
