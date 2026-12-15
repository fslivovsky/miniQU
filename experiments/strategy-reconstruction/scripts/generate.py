#!/usr/bin/env python3
"""Benchmark generators (QDIMACS).  QBFLIB is not reachable from the experiment machine, so
the benchmark set consists of parameterised families; any QDIMACS file can be added."""
import argparse
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from qrecon.qbf import write_qdimacs  # noqa: E402


def chen_interian(seed, sizes, nclauses):
    """Fixed-structure random QBF (Chen & Interian 2005): blocks alternate and end with an
    existential block; every clause has 2 literals from the innermost block and one literal
    from every other block."""
    r = random.Random(seed)
    blocks, v = [], 1
    for i, sz in enumerate(sizes):
        q = 'e' if (len(sizes) - 1 - i) % 2 == 0 else 'a'
        blocks.append((q, list(range(v, v + sz))))
        v += sz
    cls = []
    for _ in range(nclauses):
        c = []
        for i, (q, vs) in enumerate(blocks):
            for x in r.sample(vs, 2 if i == len(blocks) - 1 else 1):
                c.append(x if r.random() < .5 else -x)
        cls.append(c)
    return blocks, cls


def kbkf(t):
    """KBKF_t (Kleine Buening, Karpinski, Floegel 1995)."""
    v = iter(range(1, 10 ** 6))
    y = [next(v) for _ in range(t + 1)]
    z = [None] + [next(v) for _ in range(t)]
    x = [None] + [next(v) for _ in range(t)]
    f = [None] + [next(v) for _ in range(t)]
    blocks = [('e', [y[0], y[1], z[1]])]
    for i in range(1, t + 1):
        blocks.append(('a', [x[i]]))
        if i < t:
            blocks.append(('e', [y[i + 1], z[i + 1]]))
    blocks.append(('e', f[1:]))
    cls = [[-y[0]], [y[0], -y[1], -z[1]]]
    for i in range(1, t):
        cls.append([y[i], x[i], -y[i + 1], -z[i + 1]])
        cls.append([z[i], -x[i], -y[i + 1], -z[i + 1]])
    cls.append([y[t], x[t]] + [-f[j] for j in range(1, t + 1)])
    cls.append([z[t], -x[t]] + [-f[j] for j in range(1, t + 1)])
    for i in range(1, t + 1):
        cls.append([-x[i], f[i]])
        cls.append([x[i], f[i]])
    return blocks, cls


def qparity(n):
    """QPARITY_n: E x1..xn A z E t2..tn. t_n = parity(x), clauses z v t_n, -z v -t_n."""
    x = list(range(1, n + 1))
    z = n + 1
    t = {i: n + i for i in range(2, n + 1)}
    t[1] = x[0]
    cls = []
    for i in range(2, n + 1):
        a, b, c = t[i - 1], x[i - 1], t[i]
        cls += [[-a, -b, -c], [a, b, -c], [a, -b, c], [-a, b, c]]
    cls += [[z, t[n]], [-z, -t[n]]]
    return [('e', x), ('a', [z]), ('e', [t[i] for i in range(2, n + 1)])], cls


def equality(n):
    """EQ_n (Beyersdorff, Blinkhorn, Hinde 2018): E x A u E t; (x_i v u_i v t_i),
    (-x_i v -u_i v t_i), (-t_1 v ... v -t_n)."""
    x = list(range(1, n + 1))
    u = list(range(n + 1, 2 * n + 1))
    t = list(range(2 * n + 1, 3 * n + 1))
    cls = []
    for i in range(n):
        cls += [[x[i], u[i], t[i]], [-x[i], -u[i], t[i]]]
    cls.append([-ti for ti in t])
    return [('e', x), ('a', u), ('e', t)], cls


def completion(n):
    """CR_n (Janota & Marques-Silva 2015): E x_ij A z E a_i b_j."""
    xs = {(i, j): i * n + j + 1 for i in range(n) for j in range(n)}
    z = n * n + 1
    a = [z + 1 + i for i in range(n)]
    b = [z + 1 + n + j for j in range(n)]
    cls = []
    for (i, j), x in xs.items():
        cls += [[x, z, a[i]], [-x, -z, b[j]]]
    cls += [[-ai for ai in a], [-bj for bj in b]]
    return [('e', list(xs.values())), ('a', [z]), ('e', a + b)], cls


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--set', default='default')
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)

    def w(name, bc):
        write_qdimacs(os.path.join(a.out, name + '.qdimacs'), *bc)

    if a.set == 'small':
        for s in range(10):
            w(f'ci_8-8-20_c150_s{s}', chen_interian(s, [8, 8, 20], 150))
        for t in (2, 3, 4):
            w(f'kbkf_{t}', kbkf(t))
        for n in (3, 4, 5):
            w(f'qparity_{n}', qparity(n))
        return
    # default benchmark set
    for s in range(12):
        w(f'ci3_10-10-30_c200_s{s:02d}', chen_interian(s, [10, 10, 30], 200))
        w(f'ci3_15-15-40_c260_s{s:02d}', chen_interian(1000 + s, [15, 15, 40], 260))
        w(f'ci3_20-20-60_c380_s{s:02d}', chen_interian(2000 + s, [20, 20, 60], 380))
        w(f'ci3_25-25-80_c560_s{s:02d}', chen_interian(3000 + s, [25, 25, 80], 560))
        w(f'ci4_8-12-12-40_c400_s{s:02d}', chen_interian(4000 + s, [8, 12, 12, 40], 400))
        w(f'ci5_8-8-8-8-40_c950_s{s:02d}', chen_interian(5000 + s, [8, 8, 8, 8, 40], 950))
    for t in range(2, 13):
        w(f'kbkf_{t:02d}', kbkf(t))
    for n in range(3, 13):
        w(f'qparity_{n:02d}', qparity(n))
    for n in range(2, 9):
        w(f'eq_{n:02d}', equality(n))
    for n in range(2, 7):
        w(f'cr_{n:02d}', completion(n))


if __name__ == '__main__':
    main()
