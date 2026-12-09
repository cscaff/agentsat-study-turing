#!/usr/bin/env python3
"""Adversarial tests for rule E (exactly-one parity, phpcheck2 / solver23).

  ~/venv/bin/python sim/gen_eo.py [--out DIR]        # default $SIM_GEN/eo or sim/gen/eo
  ls $PWD/sim/gen/eo/*.cnf | MODULE=<alias of solver23x> CLS=SolverX sim/sim.sh --no-model --files-from - > /tmp/e.log
  ~/venv/bin/python sim/php_check.py /tmp/e.log --dir sim/gen/eo

Base: perfect matching on a d-regular graph (vertex clause = its incident edge vars, AMO binaries
between them).  Odd vertex count -> UNSAT (parity), even -> usually SAT; pysat labels everything.
Graphs: K_n and circulants C_n(1..d/2) (n <= 27 so edge vars stay < 352).
Variants (e_*): plain; one AMO binary missing; one vertex var replaced by a fresh escape var (with
its AMO binaries, same length); one var dropped (shorter clause); an extra vertex clause (duplicate
or fresh); repeated var in a vertex clause; positive or ternary clause instead of an AMO binary;
(-x v -x) clauses; an edge var aliased by +512/+1024 in one endpoint; >32 vertices; per-clause
literal shuffles and noise clauses.  Var numbering is always randomly permuted.
p_* = the same instances padded with 15K-20K tautologies (arena overflow, solver22+ XOVF path).
"""
import argparse, itertools, json, os, random, sys

ap = argparse.ArgumentParser()
gen = os.environ.get("SIM_GEN") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen")
ap.add_argument("--out", default=os.path.join(gen, "eo"))
ap.add_argument("--seed", type=int, default=3)
ap.add_argument("--budget", type=int, default=400000)
a = ap.parse_args()
rng = random.Random(a.seed)


def graph(n, kind):
    if kind == "K":
        return list(itertools.combinations(range(n), 2))
    d = kind  # even degree circulant
    E = set()
    for i in range(n):
        for s in range(1, d // 2 + 1):
            E.add(tuple(sorted((i, (i + s) % n))))
    return sorted(E)


def matching(n, kind):
    E = graph(n, kind)
    ev = {e: k + 1 for k, e in enumerate(E)}
    verts = [[ev[e] for e in E if v in e] for v in range(n)]
    return verts, len(E)


def amo(lits):
    return [[-x, -y] for x, y in itertools.combinations(lits, 2)]


def label(cls):
    from pysat.solvers import Glucose4
    with Glucose4(bootstrap_with=[list(dict.fromkeys(c)) for c in cls]) as s:
        s.conf_budget(a.budget)
        r = s.solve_limited()
        if r is None:
            return None
        if r:
            m = set(l for l in s.get_model() if l)
            assert all(any(l in m for l in c) for c in cls)
        return "SAT" if r else "UNSAT"


def renumber(cls, maxv=351):
    vs = sorted(set(abs(l) for c in cls for l in c if abs(l) <= maxv))
    big = sorted(set(abs(l) for c in cls for l in c if abs(l) > maxv))
    mp = dict(zip(vs, rng.sample(range(1, maxv + 1), len(vs))))
    for v in big:
        mp[v] = v  # out-of-range aliases keep their number (fresh vars, > 351)
    return [[mp[abs(l)] * (1 if l > 0 else -1) for l in c] for c in cls]


os.makedirs(a.out, exist_ok=True)
for f in os.listdir(a.out):
    if f.endswith(".cnf"):
        os.remove(os.path.join(a.out, f))
expected, counts = {}, {}


def write(name, cls, st, note):
    nv = max(abs(l) for c in cls for l in c)
    path = os.path.join(a.out, name)
    with open(path, "w") as f:
        f.write(f"c status={st} {note}\np cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")
    expected[os.path.abspath(path)] = st


def emit(cat, cls, note):
    st = label(cls)
    if st is None:
        return False
    counts[cat] = counts.get(cat, 0) + 1
    name = f"{cat}_{counts[cat]:03d}_{st}.cnf"
    write(name, cls, st, f"{cat} {note}")
    if rng.random() < .35:     # padded (overflow) copy
        vs = sorted(set(abs(l) for c in cls for l in c))
        pad = []
        for _ in range(rng.randint(15000, 20000)):
            x = rng.choice(vs)
            L = rng.choice([4, 9])
            o = [rng.choice(vs) * rng.choice([1, -1]) for _ in range(L - 2)]
            c = [x, -x] + o
            rng.shuffle(c)
            pad.append(c)
        place = rng.choice(["before", "after", "mix"])
        out = pad + cls if place == "before" else cls + pad
        if place == "mix":
            rng.shuffle(out)
        write("p_" + name, out, st, f"{cat} {note} padded {place}")
    return True


MODES = ["plain"] * 4 + ["miss_amo"] * 3 + ["escape"] * 3 + ["drop", "extra_dup", "extra_fresh",
         "dupvar", "pos_bin", "tern_bin", "diag", "alias", "many", "shuflits", "noise", "noise"]


def gen(mode):
    kind = rng.choice(["K", "K", 4, 6])
    lo = 5 if kind == "K" else kind + 3
    n = rng.randint(lo, 11 if kind == "K" else 15)
    if mode == "many":
        kind, n = 4, rng.randint(33, 37)     # > 32 vertex clauses: the rest is ignored
    verts, ne = matching(n, kind)
    nxt = [ne]

    def fresh():
        nxt[0] += 1
        return nxt[0]
    vc = [list(v) for v in verts]
    bins = [b for v in vc for b in amo(v)]
    other = []
    v = rng.randrange(n)
    if mode == "miss_amo":
        bins.remove(rng.choice(amo(vc[v])))
    elif mode == "escape":
        i = rng.randrange(len(vc[v])); f = fresh()
        old = vc[v][i]; vc[v][i] = f
        bins = [b for u in vc for b in amo(u)]
    elif mode == "drop":
        vc[v].pop(rng.randrange(len(vc[v])))
        bins = [b for u in vc for b in amo(u)]
    elif mode == "extra_dup":
        vc.append(list(vc[v])); bins += amo(vc[-1])
    elif mode == "extra_fresh":
        vc.append([fresh() for _ in range(len(vc[0]))]); bins += amo(vc[-1])
    elif mode == "dupvar":
        i, j = rng.sample(range(len(vc[v])), 2); vc[v][j] = vc[v][i]
        bins = [b for u in vc for b in amo(u) if b[0] != b[1]]
    elif mode == "pos_bin":
        b = rng.choice(amo(vc[v])); bins.remove(b); other.append([-b[0], -b[1]])
    elif mode == "tern_bin":
        b = rng.choice(amo(vc[v])); bins.remove(b); other.append(b + [fresh() * rng.choice([1, -1])])
    elif mode == "diag":
        for _ in range(rng.randint(1, 4)):
            x = rng.randint(1, ne); other.append([-x, -x])
    elif mode == "alias":
        i = rng.randrange(len(vc[v])); old = vc[v][i]
        new = old + rng.choice([512, 1024])        # fresh var with the same low 9 bits (pre-renumber)
        vc[v][i] = new
        bins = [b for u in vc for b in amo(u)]
    elif mode == "shuflits":
        for u in vc:
            rng.shuffle(u)
    elif mode == "noise":
        for _ in range(rng.randint(3, 40)):
            vs = rng.sample(range(1, ne + 1), min(3, ne))
            other.append([x * rng.choice([1, -1]) for x in vs])
    cls = vc + bins + other
    order = rng.choice(["vfirst", "bfirst", "mix"])
    if order == "bfirst":
        cls = bins + vc + other
    elif order == "mix":
        rng.shuffle(cls)
    if mode == "alias":
        # renumber the small vars only; the alias must stay aliased mod 512 to its original
        vs = sorted(set(abs(l) for c in cls for l in c if abs(l) <= 351))
        perm = dict(zip(vs, rng.sample(range(1, 352), len(vs))))
        cls = [[(perm.get(abs(l), None) or (perm[abs(l) % 512] + (abs(l) // 512) * 512 if abs(l) % 512 in perm else abs(l)))
                * (1 if l > 0 else -1) for l in c] for c in cls]
    else:
        cls = renumber(cls)
    return emit("e_" + mode, cls, f"n={n} graph={'K' if kind == 'K' else 'C' + str(kind)}")


for _ in range(400):
    if sum(counts.values()) >= 160:
        break
    gen(rng.choice(MODES))
with open(os.path.join(a.out, "expected.json"), "w") as f:
    json.dump(expected, f, indent=0)
vals = list(expected.values())
print(f"{len(vals)} files in {a.out}: SAT={vals.count('SAT')} UNSAT={vals.count('UNSAT')}; "
      + " ".join(f"{k}={v}" for k, v in sorted(counts.items())), file=sys.stderr)
