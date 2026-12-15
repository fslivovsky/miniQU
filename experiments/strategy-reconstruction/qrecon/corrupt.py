"""Deliberately corrupted decision lists (negative tests)."""
import random

from .strategy import Strategy

KINDS = ('flip', 'drop', 'default', 'weaken', 'strengthen', 'swap', 'illegal')


def corrupt(qbf, st, kind, seed):
    r = random.Random(seed)
    new = Strategy({u: list(rs) for u, rs in st.lists.items()}, dict(st.default))
    nonempty = [u for u, rs in new.lists.items() if rs]
    if not nonempty:
        return None
    u = r.choice(nonempty)
    rs = new.lists[u]
    j = r.randrange(len(rs))
    C, b = rs[j]
    if kind == 'flip':            # change the output of one rule
        rs[j] = (C, 1 - b)
    elif kind == 'drop':          # delete one rule
        del rs[j]
    elif kind == 'default':       # change a default value
        new.default[u] = 1 - new.default.get(u, 0)
    elif kind == 'weaken':        # drop a literal from a clause: the rule fires more often
        if not C:
            return None
        rs[j] = (C - {r.choice(sorted(C))}, b)
    elif kind == 'strengthen':    # add a legal literal: the rule fires less often
        cands = [v for v in qbf.pos if qbf.left_of(v, u) and v not in {abs(l) for l in C}]
        if not cands:
            return None
        v = r.choice(cands)
        rs[j] = (C | {v if r.random() < .5 else -v}, b)
    elif kind == 'swap':          # swap two adjacent rules
        if len(rs) < 2:
            return None
        j = min(j, len(rs) - 2)
        rs[j], rs[j + 1] = rs[j + 1], rs[j]
    elif kind == 'illegal':       # add a literal on a variable to the right of u
        cands = [v for v in qbf.pos if qbf.pos[v] > qbf.pos[u]]
        if not cands:
            return None
        v = r.choice(cands)
        rs[j] = (C | {v}, b)
    else:
        raise ValueError(kind)
    return new
