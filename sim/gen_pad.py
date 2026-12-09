#!/usr/bin/env python3
"""Arena-overflow versions of the XOR and PHP test sets (solver22: on load overflow the pre-phases
still run; UNSAT if one proves it, else REJECT).

  ~/venv/bin/python sim/gen_pad.py            # sim/gen/{xor,php} -> sim/gen/pad/{xor,php}
  ls $PWD/sim/gen/pad/xor/*.cnf | MODULE=<alias of solver22> sim/sim.sh --no-model --files-from - > /tmp/pad_xor.log
  (same for php -> /tmp/pad_php.log)
  ~/venv/bin/python sim/pad_check.py /tmp/pad_xor.log /tmp/pad_php.log

Each file gets 12K-25K tautological filler clauses over its own vars (labels unchanged):
length 4 (x -x y z: enters the XOR buffer, so it can push real clauses out of it) or length 9
(x -x + 7 lits: skipped by both pre-phases), placed before, after or interleaved with the real
clauses.
"""
import os, random, sys
G = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen")
rng = random.Random(7)
for sub in ("xor", "php"):
    src, dst = os.path.join(G, sub), os.path.join(G, "pad", sub)
    os.makedirs(dst, exist_ok=True)
    for f in os.listdir(dst):
        os.remove(os.path.join(dst, f))
    for f in sorted(os.listdir(src)):
        if not f.endswith(".cnf"):
            continue
        lines = open(os.path.join(src, f)).read().splitlines()
        com = [l for l in lines if l.startswith("c")]
        nv = int([l for l in lines if l.startswith("p")][0].split()[2])
        cls = [l for l in lines if l and l[0] not in "cp%"]
        vs = sorted(set(abs(int(t)) for l in cls for t in l.split()[:-1]))
        kind = rng.choice(["len4", "len9", "mix"])
        place = rng.choice(["before", "after", "interleave"])
        pad = []
        for _ in range(rng.randint(12000, 25000)):
            L = 4 if kind == "len4" or (kind == "mix" and rng.random() < .5) else 9
            L = min(L, len(vs) + 1)
            x = rng.choice(vs)
            others = rng.sample([v for v in vs if v != x], min(L - 2, len(vs) - 1))
            c = [x, -x] + [v if rng.random() < .5 else -v for v in others]
            rng.shuffle(c)
            pad.append(" ".join(map(str, c)) + " 0")
        if place == "before":
            out = pad + cls
        elif place == "after":
            out = cls + pad
        else:
            out = cls + pad
            rng.shuffle(out)
        with open(os.path.join(dst, f), "w") as fo:
            fo.write("\n".join(com) + f"\nc pad {kind} {place} {len(pad)}\np cnf {nv} {len(out)}\n"
                     + "\n".join(out) + "\n")
    print(sub, len(os.listdir(dst)), "files", file=sys.stderr)
