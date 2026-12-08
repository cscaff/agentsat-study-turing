#!/usr/bin/env python3
"""Test CNFs for the XOR/Gauss pre-phase (xorgauss.py).

  ~/venv/bin/python sim/gen_xor.py [--out sim/gen/xor] [--seed 1] [--scale 1.0]
  ~/venv/bin/python sim/run_tests.py files sim/gen/xor/*.cnf

Every instance is labelled by pysat (Glucose4 with a conflict budget, instances it cannot
decide are regenerated smaller); pure XOR systems are additionally cross-checked against
GF(2) elimination.  The label is in the file name and a `c status=` comment; an
`expected.json` with all labels is written next to the files.

Categories (file name prefix):
  a_*  random XOR systems, k=1..7 (units included), 10..500 vars, consistent (SAT) or
       inconsistent (UNSAT: near-full-rank random systems, or planted sum-of-rows contradictions).
  b_*  the same plus noise: random 3-SAT clauses, duplicated clauses, tautologies,
       clauses with a repeated literal, stronger subset clauses.
  c_*  adversarial: a system that implies XOR(V)=p plus an INCOMPLETE group for XOR(V)=1-p
       (one clause missing / a pattern duplicated instead / one clause of the wrong parity /
       replaced by a tautology, superset or repeated-literal or subset clause; the canonical
       candidate clause is sometimes the one removed).  Counting the incomplete group as an
       XOR makes Gauss find 0=1, but most of these are SAT.
  e_*  pre-phase capacity limits: more than 8192 buffer words of 7-XOR clauses or more than 256 XOR
       rows (consistent), sometimes with a contradictory pair x^y=0, x^y=1 at the very end.
  d_*  XOR-like groups that must be skipped: vars > 511 (aliasing mod 512/256 would create a
       contradiction), clauses longer than 7 (an 8-XOR whose clauses truncated to 7 literals would
       look like two complete 7-groups of opposite parity), and inconsistent systems over vars > 511.
All clause orders and literal orders within clauses are shuffled.
"""
import argparse, itertools, json, os, random, sys

ap = argparse.ArgumentParser()
ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen", "xor"))
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--scale", type=float, default=1.0, help="multiply the instance counts")
ap.add_argument("--budget", type=int, default=300000, help="pysat conflict budget per instance")
a = ap.parse_args()


# ------------------------------------------------------------------ XOR helpers
def xor_clauses(vs, rhs):
    """CNF of XOR(vs) = rhs: all clauses whose number of negations has parity 1-rhs."""
    out = []
    for neg in itertools.product((0, 1), repeat=len(vs)):
        if sum(neg) % 2 == 1 - rhs:
            out.append([-v if n else v for v, n in zip(vs, neg)])
    return out


def parity(assign, vs):
    return sum(assign[v] for v in vs) & 1


def gauss(eqs):
    """eqs: list of (vars, rhs). Returns True if consistent."""
    piv = {}
    for vs, r in eqs:
        m = 0
        for v in vs:
            m ^= 1 << v
        while m:
            p = m.bit_length() - 1
            if p in piv:
                pm, pr = piv[p]; m ^= pm; r ^= pr
            else:
                piv[p] = (m, r); break
        else:
            if r:
                return False
    return True


def rand_k(rng, kmax=7):
    return rng.choice([1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 6, 7][:{1: 1, 2: 3, 3: 7, 4: 9, 5: 10, 6: 11, 7: 12}[kmax]])


def system(rng, nv, m, consistent, kmax=7, lo=1):
    """m random equations over vars lo..lo+nv-1; planted solution if consistent."""
    assign = {v: rng.randint(0, 1) for v in range(lo, lo + nv)}
    eqs = []
    for _ in range(m):
        k = min(rand_k(rng, kmax), nv)
        vs = rng.sample(range(lo, lo + nv), k)
        eqs.append((vs, parity(assign, vs) if consistent else rng.randint(0, 1)))
    return eqs, assign


def planted_contradiction(rng, eqs):
    """Add the XOR-sum of 2-3 existing rows with flipped rhs (if it has 1..7 vars)."""
    for _ in range(200):
        rows = rng.sample(eqs, rng.choice([2, 2, 3])) if len(eqs) >= 3 else eqs[:2]
        s, r = set(), 0
        for vs, rr in rows:
            s ^= set(vs); r ^= rr
        if 1 <= len(s) <= 7:
            eqs.append((rng.sample(sorted(s), len(s)), r ^ 1))
            return True
    return False


def shuffled(rng, cls):
    cls = [rng.sample(c, len(c)) for c in cls]
    rng.shuffle(cls)
    return cls


def expand(eqs):
    out = []
    for vs, r in eqs:
        out += xor_clauses(vs, r)
    return out


# ------------------------------------------------------------------ labelling
def label(cls):
    from pysat.solvers import Glucose4
    if any(len(c) == 0 for c in cls):
        return "UNSAT"
    with Glucose4(bootstrap_with=[list(dict.fromkeys(c)) for c in cls]) as s:
        s.conf_budget(a.budget)
        r = s.solve_limited()
        if r is None:
            return None
        if r:
            m = set(x for x in s.get_model() if x)
            assert all(any(x in m for x in c) for c in cls)
        return "SAT" if r else "UNSAT"


os.makedirs(a.out, exist_ok=True)
for f in os.listdir(a.out):
    if f.endswith(".cnf"):
        os.remove(os.path.join(a.out, f))
expected, counts = {}, {}
rng = random.Random(a.seed)


def emit(cat, cls, note, eqs=None, tries=[0]):
    st = label(cls)
    if st is None:
        return False
    if eqs is not None:  # pure XOR system: pysat must agree with Gauss
        g = "SAT" if gauss(eqs) else "UNSAT"
        assert g == st, (cat, note, g, st)
    nv = max(abs(x) for c in cls for x in c)
    counts[cat] = counts.get(cat, 0) + 1
    name = f"{cat}_{counts[cat]:03d}_{st}.cnf"
    path = os.path.join(a.out, name)
    with open(path, "w") as f:
        f.write(f"c status={st} {cat} {note}\np cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")
    expected[os.path.abspath(path)] = st
    return True


def n(x):
    return max(1, int(round(x * a.scale)))


# ---------------------------------------------------------------- (a) pure XOR systems
def gen_a(want_unsat):
    kind = rng.random()
    if want_unsat and kind < 0.5:            # near-full-rank random, small
        nv = rng.randint(10, 40); m = nv + rng.randint(-2, 3)
        eqs, _ = system(rng, nv, m, False, kmax=rng.choice([3, 5, 7]))
        note = f"nearfull nv={nv} m={m}"
    else:
        nv = rng.randint(10, 500); m = rng.randint(1, max(2, min(nv // 2, 120)))
        eqs, _ = system(rng, nv, m, True, kmax=rng.choice([1, 2, 3, 4, 5, 6, 7, 7]))
        note = f"nv={nv} m={m}"
        if want_unsat:
            if not planted_contradiction(rng, eqs):
                return False
            note += " planted"
    return emit("a_xor", shuffled(rng, expand(eqs)), note, eqs)


# ---------------------------------------------------------------- (b) + noise
def noise(cls, nv, assign=None):
    out = list(cls)
    vars_ = range(1, nv + 1)
    for _ in range(rng.randint(0, max(1, nv // 4))):            # random 3-SAT, satisfied by assign if given
        vs = rng.sample(vars_, min(3, nv))
        c = [v if rng.random() < .5 else -v for v in vs]
        if assign and not any((x > 0) == bool(assign[abs(x)]) for x in c):
            c[0] = -c[0]
        out.append(c)
    for c in rng.sample(cls, min(len(cls), rng.randint(0, 20))):  # duplicates
        out.append(list(c))
    for _ in range(rng.randint(0, 10)):                           # tautologies x v -x v y
        x, y = rng.sample(vars_, 2) if nv >= 2 else (1, 1)
        out.append([x, -x, y if rng.random() < .5 else -y])
    for c in rng.sample(cls, min(len(cls), rng.randint(0, 10))):  # repeated literal (same meaning)
        c = list(c); c.insert(rng.randrange(len(c) + 1), rng.choice(c)); out.append(c)
    if assign:
        for c in rng.sample(cls, min(len(cls), rng.randint(0, 6))):  # stronger subset clauses, still satisfied
            if len(c) >= 2:
                sat = [x for x in c if (x > 0) == bool(assign[abs(x)])]
                if sat:
                    sub = [sat[0]] + rng.sample([x for x in c if x != sat[0]], rng.randint(0, len(c) - 2))
                    out.append(sub)
    return out


def gen_b(want_unsat):
    nv = rng.randint(10, 300) if not want_unsat or rng.random() < .5 else rng.randint(10, 35)
    if want_unsat and nv <= 35:
        eqs, assign = system(rng, nv, nv + rng.randint(0, 3), False, kmax=rng.choice([3, 5, 7]))
        assign = None
    else:
        eqs, assign = system(rng, nv, rng.randint(1, max(2, min(nv // 2, 80))), True)
        if want_unsat:
            planted_contradiction(rng, eqs); assign = None
    return emit("b_noise", shuffled(rng, noise(expand(eqs), nv, assign)), f"nv={nv} m={len(eqs)}")


# ---------------------------------------------------------------- (c) adversarial
def bad_group(vs, r, mode):
    """Incomplete / corrupted group for XOR(vs)=r (must not be counted as an XOR)."""
    full = xor_clauses(vs, r)
    smallest = min(vs)
    # canonical candidate: negcount 0, or negcount 1 with the negation on the smallest var
    canon = [c for c in full if sum(x < 0 for x in c) == 0 or
             (sum(x < 0 for x in c) == 1 and -smallest in c)]
    victim = canon[0] if (canon and rng.random() < .4) else rng.choice(full)
    rest = [c for c in full if c is not victim]
    if mode == "missing":
        return rest
    if mode == "dup":           # another pattern duplicated instead of the victim
        return rest + [list(rng.choice(rest))] if rest else rest
    if mode == "dupcanon":      # canonical candidate duplicated instead of another pattern
        if not canon:
            return rest
        others = [c for c in full if c is not canon[0]]
        drop = rng.choice(others) if others else None
        return [c for c in full if c is not drop] + [list(canon[0])]
    if mode == "wrongpar":      # victim replaced by a clause of the other parity (same vars)
        flip = list(victim); i = rng.randrange(len(flip)); flip[i] = -flip[i]
        return rest + [flip]
    if mode == "taut":          # victim replaced by victim + negation of one of its literals
        t = list(victim) + [-rng.choice(victim)]
        return rest + [t]
    if mode == "superset":      # victim weakened by an outside literal (fresh var added by caller)
        return rest + [list(victim) + ["FRESH"]]
    if mode == "replit":        # victim with a repeated literal: logically the same -> group complete
        t = list(victim); t.insert(rng.randrange(len(t) + 1), rng.choice(victim))
        return rest + [t]
    if mode == "subset":        # victim strengthened (subset): implies the victim -> XOR holds
        if len(victim) < 2:
            return rest
        t = list(victim); t.pop(rng.randrange(len(t)))
        return rest + [t]
    if mode == "alltaut":       # whole group replaced by 2^(k-1) distinct tautologies of length k over vs
        out, seen = [], set()
        for c in full:
            if len(c) < 2:
                return rest
            c = list(c); i, j = rng.sample(range(len(c)), 2)
            c[j] = -c[i]                 # var of position i twice with both signs; var j dropped
            if frozenset(c) not in seen:
                seen.add(frozenset(c)); out.append(c)
        return out
    if mode == "allreplit":     # every clause with a repeated literal (logically the complete group)
        return [c[:1] + c for c in full]
    raise ValueError(mode)


MODES = ["missing"] * 4 + ["dup"] * 3 + ["dupcanon"] * 2 + ["wrongpar"] * 3 + ["taut"] * 2 + \
        ["superset"] * 2 + ["replit", "subset", "alltaut", "alltaut", "allreplit"]


def gen_c():
    nv = rng.randint(12, 400)
    k = rng.randint(2, 7)
    mode = rng.choice(MODES)
    base, assign = system(rng, nv, rng.randint(0, max(1, min(nv // 3, 60))), True)
    used = set(v for vs, _ in base for v in vs)
    free = [v for v in range(1, nv + 1) if v not in used]
    if len(free) < k + 2:
        return False
    vs = rng.sample(free, k)
    p = rng.randint(0, 1)
    # make the system imply XOR(vs)=p: directly, or split over a fresh linking var t
    how = rng.random()
    eqs = list(base)
    if how < .4 or k == 1:
        eqs.append((vs, p)); how = "direct"
    else:
        t = rng.choice([v for v in free if v not in vs])
        cut = rng.randint(1, k - 1)
        A, B = vs[:cut], vs[cut:]
        c1 = rng.randint(0, 1)
        eqs.append((A + [t], c1)); eqs.append((B + [t], c1 ^ p)); how = "split"
    bad = bad_group(vs, 1 - p, mode)
    fresh = nv + 1
    bad = [[(fresh if rng.random() < .5 else -fresh) if x == "FRESH" else x for x in c] for c in bad]
    cls = expand(eqs) + bad
    if rng.random() < .3:
        cls = noise(cls, nv)
    return emit("c_adv", shuffled(rng, cls), f"k={k} mode={mode} imply={how} nv={nv}")


# ---------------------------------------------------------------- (d) must be skipped
def gen_d():
    kind = rng.choice(["alias512", "alias256", "long8", "long8b", "big_unsat", "big_sat"])
    if kind.startswith("alias"):
        mod = 512 if kind == "alias512" else 256
        nv = rng.randint(20, 200)
        eqs, assign = system(rng, nv, rng.randint(1, 30), True)
        # pairs of equations that differ only by v <-> v+mod (or +2*mod) with opposite rhs: consistent
        # (v+mod is a different var), contradictory if var indices are aliased.
        extra = []
        for _ in range(rng.randint(1, 4)):
            k = rng.randint(1, 6)
            vs = rng.sample(range(1, nv + 1), k)
            w = rng.choice(vs)
            hi = w + mod * rng.choice([1, 1, 2, 3])
            r = parity(assign, vs)  # consistent with the planted solution
            extra.append((vs, r))
            extra.append(([hi if x == w else x for x in vs], r ^ 1))
        cls = expand(eqs + extra)
        note = f"{kind} nv={nv}"
    elif kind in ("long8", "long8b"):
        nv = rng.randint(10, 300)
        eqs, _ = system(rng, nv, rng.randint(0, 30), True, kmax=5)
        L = rng.randint(8, 9) if kind == "long8b" else 8
        vs = rng.sample(range(1, nv + 1), L)
        r = rng.randint(0, 1)
        # L-XOR (clauses of length L, skipped) + complete 7-XOR on a subset with arbitrary rhs:
        # consistent since the other L-7 vars are free; truncated L-clauses would alias.
        sub = rng.sample(vs, 7)
        cls = expand(eqs) + xor_clauses(vs, r) + xor_clauses(sub, rng.randint(0, 1))
        note = f"{kind} L={L} nv={nv}"
    else:
        # systems entirely over vars > 511: the pre-phase must skip them (CDCL decides)
        lo = rng.choice([512, 600, 1000, 2000, 4000])
        nv = rng.randint(10, 30)
        eqs, _ = system(rng, nv, nv + 2 if kind == "big_unsat" else nv // 2, kind == "big_sat",
                        kmax=3, lo=lo)
        cls = expand(eqs)
        # mix in a few small-var equations so the instance is not trivially out of range
        e2, _ = system(rng, 20, 5, True, kmax=3)
        cls += expand(e2)
        note = f"{kind} lo={lo} nv={nv}"
    return emit("d_skip", shuffled(rng, cls), note)


# ---------------------------------------------------------------- (e) pre-phase capacity limits
def gen_e():
    """Consistent (SAT) systems that overflow the 8192-word clause buffer or the 256 XOR rows,
    sometimes with an inconsistent pair placed late (true UNSAT)."""
    kind = rng.choice(["buf", "rows", "buf_late_unsat", "rows_late_unsat"])
    nv = rng.randint(400, 511)
    if kind.startswith("buf"):
        assign = {v: rng.randint(0, 1) for v in range(1, nv + 1)}
        sets = [rng.sample(range(1, nv + 1), 7) for _ in range(rng.randint(16, 24))]  # 16-24 x 512 words
        eqs = [(vs, parity(assign, vs)) for vs in sets]
    else:
        eqs, assign = system(rng, nv, rng.randint(260, 400), True, kmax=3)
    cls = shuffled(rng, expand(eqs))
    if kind.endswith("late_unsat"):
        vs = rng.sample(range(1, nv + 1), 2)
        cls += [list(c) for c in xor_clauses(vs, 0) + xor_clauses(vs, 1)]   # x^y=0 and x^y=1, at the end
    return emit("e_cap", cls, f"{kind} nv={nv} m={len(eqs)}")


plan = [(gen_a, (False,), n(55)), (gen_a, (True,), n(55)), (gen_b, (False,), n(45)),
        (gen_b, (True,), n(45)), (gen_c, (), n(150)), (gen_d, (), n(50)),
        (gen_e, (), n(20))]
for fn, args, cnt in plan:
    made = 0
    for _ in range(cnt * 20):
        if made == cnt:
            break
        made += bool(fn(*args))
    print(f"{fn.__name__}{args}: {made}/{cnt}", file=sys.stderr)
with open(os.path.join(a.out, "expected.json"), "w") as f:
    json.dump(expected, f, indent=0)
vals = list(expected.values())
print(f"{len(vals)} instances in {a.out}: SAT={vals.count('SAT')} UNSAT={vals.count('UNSAT')}; "
      + " ".join(f"{k}={v}" for k, v in sorted(counts.items())))
