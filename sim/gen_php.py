#!/usr/bin/env python3
"""Test CNFs for the pigeonhole / colouring pre-phase (phpcheck.py, solver21).

  ~/venv/bin/python sim/gen_php.py [--out DIR] [--seed 1]      # default $SIM_GEN/php or sim/gen/php
  ~/venv/bin/python sim/run_tests.py -j 3 --module solver21 files sim/gen/php/*.cnf
  ls $PWD/sim/gen/php/*.cnf | MODULE=solver21x CLS=SolverX sim/sim.sh --files-from - > /tmp/p.log
  ~/venv/bin/python sim/php_check.py /tmp/p.log            # hardware vs independent reference

Every instance is labelled by pysat (Glucose4, conflict budget; undecided ones are regenerated
smaller).  Label in the file name, a `c status=` comment and expected.json.

Rule under test: all-positive clauses of equal length k (3..32 lits, distinct vars < 352, first
32) are pigeons, position = literal index in load order; positions grouped into classes S1
(single) or S2 (pairs {2m,2m+1}); pigeons u, v conflict if (-u_p v -v_q) is present for all p, q
in each class; a (greedy) clique larger than the number of classes means UNSAT.

Prefixes:
  a_php   PHP(n+1,n) UNSAT and PHP(n,n) SAT (clique exactly at the limit), S1.
  a_php2  2 vars per hole (S2 classes), UNSAT and SAT.
  a_col   graph colouring with an embedded K_{c+1} (UNSAT) / K_c (SAT), random extra edges.
  c_*     adversarial (mostly SAT, must not fire): one binary missing, binary at the wrong
          position, pair-class partner binary missing (cross / straight), pigeons sharing a var,
          duplicated clauses + a missing binary, pigeon with a negated literal or x and -x,
          mixed-length pigeon (also as the first pigeon), out-of-range vars (352..511 chosen so that a
          12-bit matrix address would alias, and +512 / +1024 aliases of 9-bit truncation),
          32 decoy pigeons before the real ones, random per-pigeon literal order.
  n_*     real UNSAT structure with noise (random clauses, all-positive 3-clauses first,
          duplicated clauses, consistent literal permutation, extra pigeons).
  s_stale stale-state pairs: `_a` = full PHP (sets matrix bits), `_b` = the same vars with one
          binary missing (SAT).  Run a then b in one sim process (sim.sh --files-from keeps order).
Var numbering is randomly permuted in every instance (blocks are not consecutive).
"""
import argparse, itertools, json, os, random, sys

ap = argparse.ArgumentParser()
gen = os.environ.get("SIM_GEN") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen")
ap.add_argument("--out", default=os.path.join(gen, "php"))
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--budget", type=int, default=400000)
a = ap.parse_args()
rng = random.Random(a.seed)
PV, PK, PN = 352, 32, 32


# ------------------------------------------------------------------ structures
class Inst:
    """pigeons: list of literal lists (positive ints); bins: list of (a, b) meaning (-a v -b);
    other: extra clauses.  Vars are abstract ints 1..nv until renumber()."""
    def __init__(self):
        self.pigs, self.bins, self.other, self.nv = [], [], [], 0

    def var(self):
        self.nv += 1
        return self.nv

    def clauses(self, order="pigs_first"):
        p = [list(c) for c in self.pigs]
        b = [[-x, -y] for x, y in self.bins]
        o = [list(c) for c in self.other]
        if order == "pigs_first":
            cls = p + b + o
        elif order == "bins_first":
            cls = b + p + o
        else:
            cls = p + b + o
            rng.shuffle(cls)  # pigeon order (and so pigeon indices) changes, positions do not
        return cls


def php(P, H, w=1):
    """P pigeons, H holes, w vars per hole (positions h*w + t)."""
    I = Inst()
    x = [[[I.var() for _ in range(w)] for _ in range(H)] for _ in range(P)]
    for i in range(P):
        I.pigs.append([x[i][h][t] for h in range(H) for t in range(w)])
    for h in range(H):
        for i, j in itertools.combinations(range(P), 2):
            for t in range(w):
                for s in range(w):
                    I.bins.append((x[i][h][t], x[j][h][s]))
    I.x = x
    return I


def colouring(V, c, clique, p_edge):
    I = Inst()
    x = [[I.var() for _ in range(c)] for _ in range(V)]
    K = rng.sample(range(V), clique)
    E = set(itertools.combinations(sorted(K), 2))
    for u, v in itertools.combinations(range(V), 2):
        if rng.random() < p_edge:
            E.add((u, v))
    for v in range(V):
        I.pigs.append(list(x[v]))
    for u, v in sorted(E):
        for col in range(c):
            I.bins.append((x[u][col], x[v][col]))
    I.x = x
    return I


def renumber(cls, maxv=PV - 1, fixed=None):
    """Random injective renumbering of the vars into 1..maxv (fixed: var -> number kept)."""
    vs = sorted(set(abs(l) for c in cls for l in c))
    fixed = fixed or {}
    pool = [n for n in range(1, maxv + 1) if n not in set(fixed.values())]
    free = [v for v in vs if v not in fixed]
    assert len(pool) >= len(free), (len(pool), len(free))
    mp = dict(zip(free, rng.sample(pool, len(free))))
    mp.update(fixed)
    return [[(mp[abs(l)] if l > 0 else -mp[abs(l)]) for l in c] for c in cls], mp


# ------------------------------------------------------------------ labelling / output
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


os.makedirs(a.out, exist_ok=True)
for f in os.listdir(a.out):
    if f.endswith(".cnf"):
        os.remove(os.path.join(a.out, f))
expected, counts = {}, {}


def emit(cat, cls, note, want=None, name=None):
    st = label(cls)
    if st is None or (want and st != want):
        return False
    nv = max(abs(l) for c in cls for l in c)
    counts[cat] = counts.get(cat, 0) + 1
    name = name or f"{cat}_{counts[cat]:03d}_{st}.cnf"
    path = os.path.join(a.out, name)
    with open(path, "w") as f:
        f.write(f"c status={st} {cat} {note}\np cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")
    expected[os.path.abspath(path)] = st
    return True


def finish(I, order=None):
    cls = I.clauses(order or rng.choice(["pigs_first", "bins_first", "mixed"]))
    cls, _ = renumber(cls)
    return cls


# ------------------------------------------------------------------ (a) real instances
def gen_php(sat):
    n = rng.randint(2, 7)
    I = php(n if sat else n + 1, n)
    return emit("a_php", finish(I), f"P={n if sat else n + 1} H={n}", "SAT" if sat else "UNSAT")


def gen_php2(sat):
    n = rng.randint(2, 5)
    I = php(n if sat else n + 1, n, w=2)
    if rng.random() < .3:  # odd length: one extra single-position class (a fresh hole with 1 var)
        h = []
        for i, pg in enumerate(I.pigs):
            v = I.var(); pg.append(v); h.append(v)
        for i, j in itertools.combinations(range(len(I.pigs)), 2):
            I.bins.append((h[i], h[j]))
        note = " odd"
    else:
        note = ""
    return emit("a_php2", finish(I), f"P={len(I.pigs)} H={n} w=2{note}", "SAT" if sat else "UNSAT")


def gen_col(sat):
    c = rng.randint(3, 6)
    V = rng.randint(c + 2, 25)
    I = colouring(V, c, c if sat else c + 1, rng.choice([0, .05, .1, .2]))
    return emit("a_col", finish(I), f"V={V} c={c}", None if sat else "UNSAT")


# ------------------------------------------------------------------ (c) adversarial
def pick_bin(I, pred=lambda b: True):
    cand = [k for k, b in enumerate(I.bins) if pred(b)]
    return rng.choice(cand)


def adv(mode):
    w = 2 if mode.startswith("s2") else 1
    n = rng.randint(2, 6 if w == 1 else 4)
    I = php(n + 1, n, w)
    x = I.x
    order = None
    if mode == "miss1":
        I.bins.pop(pick_bin(I))
    elif mode == "wrongpos":
        k = pick_bin(I); u, v = I.bins.pop(k)
        # find the pigeons/holes of u, v and use another hole for v
        loc = {x[i][h][t]: (i, h, t) for i in range(n + 1) for h in range(n) for t in range(w)}
        j, h, t = loc[v]
        I.bins.append((u, x[j][(h + rng.randint(1, n - 1)) % n][t]))
    elif mode in ("s2_cross", "s2_straight"):
        cross = mode == "s2_cross"
        loc = {x[i][h][t]: (i, h, t) for i in range(n + 1) for h in range(n) for t in range(w)}
        I.bins.pop(pick_bin(I, lambda b: (loc[b[0]][2] != loc[b[1]][2]) == cross))
    elif mode == "share":
        i, j = rng.sample(range(n + 1), 2); h = rng.randrange(n)
        sv, dv = x[i][h][0], x[j][h][0]
        I.pigs[j] = [sv if l == dv else l for l in I.pigs[j]]
        I.bins = [(sv if p == dv else p, sv if q == dv else q) for p, q in I.bins]
        I.bins = [b for b in I.bins if b[0] != b[1]]
    elif mode == "dups":
        I.bins.pop(pick_bin(I))
        I.bins += [rng.choice(I.bins) for _ in range(rng.randint(5, 40))]
        I.pigs += [list(rng.choice(I.pigs)) for _ in range(rng.randint(1, 4))]
        I.bins += [(b[1], b[0]) for b in rng.sample(I.bins, min(10, len(I.bins)))]
    elif mode == "negpig":
        i = rng.randrange(n + 1); p = rng.randrange(len(I.pigs[i]))
        I.pigs[i] = list(I.pigs[i])
        I.other.append([-l if k == p else l for k, l in enumerate(I.pigs[i])])
        I.pigs.pop(i)
    elif mode == "tautpig":
        i = rng.randrange(n + 1); pg = list(I.pigs.pop(i))
        p, q = rng.sample(range(len(pg)), 2)
        pg[q] = -pg[p]           # x and -x, same length: a tautology
        I.other.append(pg)
    elif mode in ("mixed", "mixed_first"):
        i = 0 if mode == "mixed_first" else rng.randrange(n + 1)
        I.pigs[i] = I.pigs[i] + [I.var()]   # extra free literal: pigeon i can escape
    elif mode == "dupvar":
        i = rng.randrange(n + 1); pg = list(I.pigs[i])
        p, q = rng.sample(range(len(pg)), 2); pg[q] = pg[p]
        I.pigs[i] = pg
    elif mode == "len33":
        # 17 pigeons of length 33: first 32 positions = 16 S2 hole pairs fully excluded, position 32
        # a private var per pigeon -> SAT.  Truncating to 32 lits would give a 17-clique > 16.
        I = php(17, 16, 2)
        for pg in I.pigs:
            pg.append(I.var())
        order = "pigs_first"
    elif mode == "decoys":
        # 32 conflict-free all-positive pigeons of the same length first: the real ones are ignored
        I.bins.pop(pick_bin(I)) if rng.random() < .5 else None
        k = len(I.pigs[0])
        dec = [[I.var() for _ in range(k)] for _ in range(32)]
        I.pigs = dec + I.pigs
        order = "pigs_first"
    elif mode == "shufpos":
        for pg in I.pigs:
            rng.shuffle(pg)
    elif mode == "bigvar":
        # replace one binary's var by an out-of-range alias (fresh var): SAT
        k = pick_bin(I); u, v = I.bins.pop(k)
        cls = I.clauses(rng.choice(["pigs_first", "bins_first"]))
        cls, mp = renumber(cls + [[-u, -v]])
        cls.pop()                                    # drop the marker, keep numbering
        U, Vv = mp[u], mp[v]
        lo, hi = min(U, Vv), max(U, Vv)
        target = ((lo * 11 + (hi >> 5)) % 4096, hi & 31)
        used = set(abs(l) for c in cls for l in c)
        opts = []
        for alias in range(PV, 512):     # 12-bit matrix address alias of (lo, hi)
            for other in (U, Vv):
                l2, h2 = min(alias, other), max(alias, other)
                if ((l2 * 11 + (h2 >> 5)) % 4096, h2 & 31) == target and alias not in used:
                    opts.append((alias, other))
        kind = rng.choice(["addr", "p512", "p1024"]) if opts else rng.choice(["p512", "p1024"])
        if kind == "addr":
            al, other = rng.choice(opts)
        else:
            other = rng.choice([U, Vv]); al = (U + Vv - other) + (512 if kind == "p512" else 1024)
        cls.append([-al, -other])
        rng.shuffle(cls)
        return emit("c_adv", cls, f"mode=bigvar/{kind} n={n}")
    elif mode == "bigpig":
        # one pigeon var >= 352 (its alias mod 512 / 12-bit address would complete the clique)
        cls = finish(I, "pigs_first")
        i = rng.randrange(n + 1)
        pg = cls[i]; p = rng.randrange(len(pg))
        pg[p] = pg[p] + rng.choice([512, 1024])      # var+512: same low 9 bits, fresh var -> escape
        return emit("c_adv", cls, f"mode=bigpig n={n}")
    else:
        raise ValueError(mode)
    return emit("c_adv", finish(I, order), f"mode={mode} n={n} w={w}")


ADV = ["miss1"] * 3 + ["wrongpos"] * 2 + ["s2_cross"] * 2 + ["s2_straight"] * 2 + ["share"] * 2 + \
      ["dups"] * 2 + ["negpig", "tautpig", "mixed", "mixed_first", "dupvar", "decoys",
                      "shufpos", "bigvar", "bigvar", "bigpig"]


# ------------------------------------------------------------------ (n) noise on real structure
def noisy():
    kind = rng.choice(["clauses", "pos3first", "dupl", "perm", "extrapigs"])
    w = rng.choice([1, 1, 2])
    n = rng.randint(2, 6 if w == 1 else 4)
    I = php(n + 1, n, w)
    if kind == "clauses":
        for _ in range(rng.randint(5, 60)):
            vs = rng.sample(range(1, I.nv + 1), 3)
            I.other.append([v if rng.random() < .5 else -v for v in vs])
    elif kind == "pos3first":
        vs = [I.var() for _ in range(6)]
        I.pigs = [vs[:3], vs[3:]] + I.pigs if len(I.pigs[0]) != 3 else I.pigs
    elif kind == "dupl":
        I.bins += [rng.choice(I.bins) for _ in range(30)]
        I.pigs += [list(rng.choice(I.pigs)) for _ in range(3)]
    elif kind == "perm":
        perm = list(range(len(I.pigs[0]))); rng.shuffle(perm)
        I.pigs = [[pg[p] for p in perm] for pg in I.pigs]   # same permutation for all pigeons
    elif kind == "extrapigs":
        k = len(I.pigs[0])
        for _ in range(rng.randint(1, 5)):
            I.pigs.append([I.var() for _ in range(k)])
    return emit("n_noise", finish(I), f"kind={kind} n={n} w={w}")


# ------------------------------------------------------------------ (s) stale-state pairs
def stale(idx):
    n = rng.randint(3, 6)
    I = php(n + 1, n)
    cls, mp = renumber(I.clauses("pigs_first"))
    full = [list(c) for c in cls]
    k = rng.choice([i for i, c in enumerate(cls) if len(c) == 2])
    miss = cls[:k] + cls[k + 1:]
    ok1 = emit("s_stale", full, f"pair {idx} part a (sets bits)", "UNSAT", name=f"s_stale_{idx:03d}_a_UNSAT.cnf")
    if not ok1:
        return False
    return emit("s_stale", miss, f"pair {idx} part b (one binary missing)", "SAT",
                name=f"s_stale_{idx:03d}_b_SAT.cnf")


plan = [("a_php UNSAT", lambda: gen_php(False), 25), ("a_php SAT", lambda: gen_php(True), 12),
        ("a_php2 UNSAT", lambda: gen_php2(False), 18), ("a_php2 SAT", lambda: gen_php2(True), 8),
        ("a_col UNSAT", lambda: gen_col(False), 20), ("a_col SAT", lambda: gen_col(True), 12),
        ("c_adv", lambda: adv(rng.choice(ADV)), 140), ("n_noise", noisy, 45)]
for name, fn, cnt in plan:
    made = 0
    for _ in range(cnt * 30):
        if made == cnt:
            break
        made += bool(fn())
    print(f"{name}: {made}/{cnt}", file=sys.stderr)
pairs = 0
for i in range(1, 200):
    if pairs == 10:
        break
    pairs += bool(stale(pairs + 1))
print(f"s_stale pairs: {pairs}/10", file=sys.stderr)
with open(os.path.join(a.out, "expected.json"), "w") as f:
    json.dump(expected, f, indent=0)
vals = list(expected.values())
print(f"{len(vals)} instances in {a.out}: SAT={vals.count('SAT')} UNSAT={vals.count('UNSAT')}; "
      + " ".join(f"{k}={v}" for k, v in sorted(counts.items())))
