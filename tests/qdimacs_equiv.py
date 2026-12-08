#!/usr/bin/env python3
"""Add equivalences between existential variables to a QDIMACS formula.

Usage: qdimacs_equiv.py SEED PAIRS < IN.qdimacs > OUT.qdimacs

Adds PAIRS times the two binary clauses that make two existential variables
equal or opposite (random blocks, so that the inner one can be replaced by
the outer one; half of them inside the outermost block if it is
existential, for the certificate), and sometimes a chain of three.  About
a third of them start with a universal variable.  Input for
tests/fuzz_extend.sh: random formulas have no equivalent literals.
"""
import random
import sys

rng = random.Random(int(sys.argv[1]))
pairs = int(sys.argv[2])
prefix, clauses, exist, outer, univ, depth = [], [], [], [], [], {}
for line in sys.stdin:
    word = line.split()
    if not word or word[0] in ("c", "p"):
        continue
    if word[0] in ("a", "e"):
        prefix.append(line.strip())
        for x in word[1:-1]:
            depth[int(x)] = len(prefix)
        if word[0] == "a":
            univ += [int(x) for x in word[1:-1]]
        if word[0] == "e":
            exist += [int(x) for x in word[1:-1]]
            if len(prefix) == 1:
                outer = [int(x) for x in word[1:-1]]
    else:
        clauses.append(line.strip())
vars_ = max(abs(int(x)) for line in prefix for x in line.split()[1:-1])
for _ in range(pairs):
    if len(exist) < 3:
        break
    # Half of them in the certificate block, if it is existential.
    pool = outer if len(outer) > 2 and rng.random() < 0.5 else exist
    chain = rng.sample(pool, 3 if rng.random() < 0.3 else 2)
    # Sometimes the first one is a universal variable instead: left of
    # the others as a rule (they can be replaced by it), rarely not (the
    # formula is false then).
    if univ and rng.random() < 0.3:
        u = rng.choice(univ)
        inner = [x for x in exist if depth[x] > depth[u]]
        if len(inner) >= len(chain) - 1 and rng.random() < 0.9:
            chain = [u] + rng.sample(inner, len(chain) - 1)
        else:
            chain[0] = u
    for x, y in zip(chain, chain[1:]):
        if rng.random() < 0.5:
            y = -y
        clauses += [f"{-x} {y} 0", f"{x} {-y} 0"]
rng.shuffle(clauses)
print(f"p cnf {vars_} {len(clauses)}")
print("\n".join(prefix + clauses))
