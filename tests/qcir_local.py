#!/usr/bin/env python3
"""Formulas on which clause learning needs expansion, but only in a small part.

Usage: qcir_local.py N [K [GATES [UNIVERSALS [SEED]]]]

  exists X  forall Z, W .  chain_1 and ... and chain_K and payload

chain_j = z_j xor x_j1 xor ... xor x_jN, as a chain of xor gates that starts
with the universal variable z_j.  The formula is false (the universal player
sets z_j to the negated parity of the x_ji), every gate of a chain depends on
z_j, and a clause learnt without expansion excludes one assignment of the
x_ji only: Q-resolution needs exponentially many of them, while the two
copies of a chain under z_j = 0 and z_j = 1 are refuted in linear size.

payload = q or not q', where q is a random and/or circuit of GATES gates over
X, Z and the UNIVERSALS variables W, and q' is the same function built
separately, so the payload is true but is no syntactic tautology.  It has
nothing to do with the refutation, but its gates depend on the universal
variables as well, so expanding "the formula" copies it for every assignment.
"""
import random
import sys


def main():
    args = [int(a) for a in sys.argv[1:]]
    n = args[0]
    k = args[1] if len(args) > 1 else 1
    gates = args[2] if len(args) > 2 else 0
    m = args[3] if len(args) > 3 else 0
    rng = random.Random(args[4] if len(args) > 4 else 0)
    xs = [['x%d_%d' % (j, i) for i in range(n)] for j in range(k)]
    zs = ['z%d' % j for j in range(k)]
    ws = ['w%d' % i for i in range(m)]
    lines, count = [], [0]

    def gate(kind, ins):
        count[0] += 1
        name = 'g%d' % count[0]
        lines.append('%s = %s(%s)' % (name, kind, ', '.join(ins)))
        return name

    def neg(a):
        return a[1:] if a[0] == '-' else '-' + a

    def xor(a, b):
        return gate('or', [gate('and', [a, neg(b)]), gate('and', [neg(a), b])])

    top = []
    for j in range(k):
        t = zs[j]
        for x in xs[j]:
            t = xor(t, x)
        top.append(t)
    if gates:
        leaves = [x for row in xs for x in row] + zs + ws
        # The same random circuit twice: once as it is, once negated with the
        # negations at the leaves.
        pos, negd = list(leaves), [neg(l) for l in leaves]
        for _ in range(gates):
            kind = rng.choice(['and', 'or'])
            idx = [rng.randrange(len(pos)) for _ in range(rng.choice([2, 2, 3]))]
            flips = [rng.random() < 0.3 for _ in idx]
            ins = [neg(pos[i]) if f else pos[i] for i, f in zip(idx, flips)]
            dual = [neg(negd[i]) if f else negd[i] for i, f in zip(idx, flips)]
            pos.append(gate(kind, ins))
            negd.append(gate('or' if kind == 'and' else 'and', dual))
        # Everything is in the cone of the last gates.
        q = gate('or', pos[-min(gates, 8):])
        nq = gate('and', negd[-min(gates, 8):])
        top.append(gate('or', [q, nq]))
    out = gate('and', top)
    print('#QCIR-G14')
    print('exists(%s)' % ', '.join(x for row in xs for x in row))
    print('forall(%s)' % ', '.join(zs + ws))
    print('output(%s)' % out)
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
