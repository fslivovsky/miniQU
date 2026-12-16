#!/usr/bin/env python3
"""Is Balabanov-Jiang extraction sound for Q-resolution with dependencies by cones?

QLRUP proofs written by miniQU with --conedeps (no expansion, mode 0) are replayed with the
reduction rule of the proof format: a universal literal u (of the file) can be reduced from a
clause if no existential variable of the file right of u and no gate variable depending on u
occurs in it, where a gate depends on u if u is in its cone or u precedes an existential
variable of its cone.  (True formulas: the term steps on the dual formula, as in qcir.py.)
Every reduction step C v l -> C (rightmost reducible literal first) gives a rule (C, b) for the
variable of l.  The strategy is then checked by brute force against the circuit, in two
variants of the conditions:

  V0  the whole clause C (plain BJ); a condition may read a gate whose cone contains variables
      after u -- reported when that happens in a play ('reads later variable')
  V1  C restricted to variables available at u's turn: variables of the file before u and
      gates whose cone lies entirely before u (the restriction of guards to D(u), as in the
      dependency-aware extraction of QbfLean/LDQCons.lean)

Usage: cone_extraction_check.py GENERATOR N [--start S --vars V --gates G --blocks B]
"""
import argparse
import collections
import itertools
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from qrecon.qcir import QCIR  # noqa: E402
from qrecon.qlrup import steps  # noqa: E402

MINIQU = os.environ.get('MINIQU_QCIR', 'miniQU')


class Later(Exception):
    pass


def cones(qc):
    cone = {}
    for g in sorted(qc.gates):
        s = set()
        for l in qc.gates[g][1]:
            v = abs(l)
            s |= {v} if v <= qc.n else cone[v]
        cone[g] = frozenset(s)
    return cone


def replay(qc, qtype, cone, path, side):
    """Returns (list of rules (u, C, b) in proof order, ok flag)."""
    blk = qc.block

    def depends(x, u):   # does variable x (existential of this side, or gate) depend on u
        if x <= qc.n:
            return qtype[x] == 'e' and blk[u] < blk[x]
        return u in cone[x] or any(qtype[y] == 'e' and blk[u] < blk[y] for y in cone[x])

    def reducible(C, l):
        u = abs(l)
        if u > qc.n or qtype[u] != 'a' or -l in C:
            return False
        return not any(depends(abs(m), u) for m in C if abs(m) > qc.n or qtype[abs(m)] == 'e')

    rules = []

    def reduce(C):
        C = set(C)
        while True:
            red = [l for l in C if reducible(C, l)]
            if not red:
                return frozenset(C)
            l = max(red, key=lambda l: (blk[abs(l)], abs(l)))
            C.discard(l)
            rules.append((abs(l), frozenset(C), 0 if l > 0 else 1))

    cons = {}
    neg = side == 't'
    for k, cid, t, gate, lits, ants in steps(path):
        if k in ('x', 'e', 'i'):
            raise RuntimeError('expansion step')
        if k == 'd' or t != side:
            continue
        C = frozenset(-l for l in lits) if neg else frozenset(lits)
        if k == 'o':
            cons[cid] = reduce(C)
        else:
            R = cons[ants[0]]
            for a in ants[1:]:
                A = cons[a]
                clash = [l for l in R if -l in A]
                if not clash:
                    continue
                if len(clash) > 1:
                    raise RuntimeError('several clashes')
                p = clash[0]
                R = reduce((R - {p}) | (A - {-p}))
            if not R <= C:
                raise RuntimeError(f'derived clause {cid} not contained in the proof clause')
            cons[cid] = R
            if not R:
                return rules
    raise RuntimeError('no empty constraint')


def block_order(qc, qtype, cone, rules):
    """Order of the variables: by block; inside a block of the strategy player, a topological
    order of 'the guards of u read v' (None if cyclic).  Also: does any guard read a variable
    of a later block?"""
    reads = collections.defaultdict(set)
    later_block = False
    for u, C, b in rules:
        for l in C:
            x = abs(l)
            vs = {x} if x <= qc.n else cone[x]
            for v in vs:
                if qc.block[v] > qc.block[u]:
                    later_block = True
                elif qc.block[v] == qc.block[u] and v != u:
                    reads[u].add(v)
    order = []
    for bi in range(qc.nblocks):
        vs = [v for v in range(1, qc.n + 1) if qc.block[v] == bi]
        done, temp = set(), set()
        out = []

        def visit(v):
            if v in done:
                return True
            if v in temp:
                return False
            temp.add(v)
            for w in reads.get(v, ()):
                if not visit(w):
                    return False
            temp.discard(v)
            done.add(v)
            out.append(v)
            return True
        for v in vs:
            if not visit(v):
                return None, later_block
        order += out
    return order, later_block


def check(qc, qtype, cone, rules, side, variant, order=None):
    """Brute force; returns 'win', 'lose' or 'reads later variable'."""
    player = 'a'                          # the strategy player of this side (dual for 't')
    order = order or sorted(range(1, qc.n + 1), key=lambda v: (qc.block[v], v))
    pos = {v: i for i, v in enumerate(order)}
    lists = collections.defaultdict(list)
    for u, C, b in rules:
        if variant == 'V1':
            C = frozenset(l for l in C if (abs(l) <= qc.n and pos[abs(l)] < pos[u]) or
                          (abs(l) > qc.n and all(pos[y] < pos[u] for y in cone[abs(l)])))
        lists[u].append((C, b))
    others = [v for v in order if qtype[v] != player]
    for bits in itertools.product((False, True), repeat=len(others)):
        val = dict(zip(others, bits))
        later = set(v for v in order if qtype[v] == player)
        memo = {}

        def lv(l):
            v = abs(l)
            if v <= qc.n:
                if v in later:
                    raise Later()
                x = val[v]
            else:
                if v not in memo:
                    kind, ins = qc.gates[v]
                    xs = [lv(i) for i in ins]
                    memo[v] = all(xs) if kind == 'and' else any(xs)
                x = memo[v]
            return x if l > 0 else not x
        try:
            for v in order:
                if qtype[v] != player:
                    continue
                r = 0
                for C, b in lists[v]:
                    if all(not lv(l) for l in C):
                        r = b
                        break
                val[v] = bool(r)
                later.discard(v)
                memo.clear()   # gates may have been evaluated before? (only with all inputs set)
            out = lv(qc.output)
        except Later:
            return 'reads later variable'
        if out != (side == 't'):
            return 'lose'
    return 'win'


def check_lazy(qc, qtype, cone, rules, side):
    """V4: the strategy player computes its variables on demand: a variable's value may use
    later variables of its own player (computed recursively, cycles detected), but only
    opponent variables already played.  Returns 'win', 'lose', 'needs later opponent move'
    or 'cyclic'."""
    player = 'a'
    order = sorted(range(1, qc.n + 1), key=lambda v: (qc.block[v], v))
    lists = collections.defaultdict(list)
    for u, C, b in rules:
        lists[u].append((C, b))
    others = [v for v in order if qtype[v] != player]

    class Cyc(Exception):
        pass
    worst = 'win'
    for bits in itertools.product((False, True), repeat=len(others)):
        given = dict(zip(others, bits))
        played = set()
        sval, busy, gmemo = {}, set(), {}

        def lv(l):
            v = abs(l)
            if v <= qc.n:
                if qtype[v] != player:
                    if v not in played:
                        raise Later()
                    x = given[v]
                else:
                    x = strat(v)
            else:
                if v not in gmemo:
                    kind, ins = qc.gates[v]
                    xs = [lv(i) for i in ins]
                    gmemo[v] = all(xs) if kind == 'and' else any(xs)
                x = gmemo[v]
            return x if l > 0 else not x

        def guard(C):          # every literal false; any true literal decides, order-free
            pending = False
            for l in C:
                try:
                    if lv(l):
                        return False
                except Later:
                    pending = True
            if pending:
                raise Later()
            return True

        def strat(v):
            if v in sval:
                return sval[v]
            if v in busy:
                raise Cyc()
            busy.add(v)
            r = 0
            for C, b in lists[v]:
                if guard(C):
                    r = b
                    break
            busy.discard(v)
            sval[v] = bool(r)
            return sval[v]
        try:
            for v in order:
                if qtype[v] != player:
                    played.add(v)
                else:
                    strat(v)
            out = lv(qc.output)
        except Later:
            return 'needs later opponent move'
        except Cyc:
            return 'cyclic'
        if out != (side == 't'):
            worst = 'lose'
    return worst


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('generator')
    ap.add_argument('n', type=int)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--vars', default='12')
    ap.add_argument('--gates', default='40')
    ap.add_argument('--blocks', default='5')
    ap.add_argument('--show', type=int, default=3)
    a = ap.parse_args()
    stats = collections.Counter()
    shown = 0
    with tempfile.TemporaryDirectory() as d:
        for seed in range(a.start, a.start + a.n):
            f = os.path.join(d, 'f.qcir')
            txt = subprocess.run([sys.executable, a.generator, str(seed), '--vars', a.vars,
                                  '--gates', a.gates, '--blocks', a.blocks],
                                 capture_output=True, text=True, check=True).stdout
            open(f, 'w').write(txt)
            prf = os.path.join(d, 'f.qlrup')
            r = subprocess.run([MINIQU, '--verb=0', f'--proof={prf}', '--conedeps', '--no-expand',
                                '--no-expanddual', '--mode=0', f], capture_output=True, text=True)
            res = r.stdout.strip().splitlines()[-1]
            side = 'c' if res == 'UNSATISFIABLE' else 't'
            qc = QCIR(f)
            qtype = dict(qc.qtype) if side == 'c' else \
                {v: ('a' if q == 'e' else 'e') for v, q in qc.qtype.items()}
            cone = cones(qc)
            try:
                rules = replay(qc, qtype, cone, prf, side)
            except RuntimeError as e:
                stats[(side, 'replay: ' + str(e)[:40])] += 1
                continue
            v0 = check(qc, qtype, cone, rules, side, 'V0')
            v1 = check(qc, qtype, cone, rules, side, 'V1')
            order, lb = block_order(qc, qtype, cone, rules)
            v2 = 'cyclic' if order is None else check(qc, qtype, cone, rules, side, 'V0', order)
            v3 = 'cyclic' if order is None else check(qc, qtype, cone, rules, side, 'V1', order)
            v4 = check_lazy(qc, qtype, cone, rules, side)
            stats[(side, 'V0 ' + v0, 'V1 ' + v1, 'V2 ' + v2, 'V3 ' + v3, 'V4 ' + v4,
                   'later block read' if lb else '')] += 1
            if v4 != 'win' and shown < a.show:
                shown += 1
                print(f"--- seed {seed} ({'false' if side == 'c' else 'true'}): V0 {v0}, V1 {v1}, V2 {v2}, V3 {v3}, V4 {v4}")
                print(txt)
    for k, v in sorted(stats.items()):
        print(k, v)


if __name__ == '__main__':
    main()
