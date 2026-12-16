"""Brute-force check of a decision-list strategy against the QCIR semantics (small formulas).

False formula (side 'c'): the lists define the universal variables; for every assignment of
the existential variables (taken in prefix order, the universal ones computed from the lists
as soon as they come) the output must be false.  True formula (side 't'): the lists define the
existential variables and the output must be true for every assignment of the universal ones.
Conditions may mention gate variables; a gate is evaluated on the circuit, which is possible
because every gate in a condition of u only depends on variables before u."""
import itertools


def gate_value(qc, g, val, memo):
    if g in memo:
        return memo[g]
    kind, ins = qc.gates[g]
    vs = [lit_value(qc, l, val, memo) for l in ins]
    r = all(vs) if kind == 'and' else any(vs)
    memo[g] = r
    return r


def lit_value(qc, l, val, memo):
    v = abs(l)
    x = val.get(v) if v <= qc.n else gate_value(qc, v, val, memo)
    if x is None:
        raise ValueError(f"condition reads variable {v} before it is assigned")
    return x if l > 0 else not x


def check(qc, strategy, side, limit=20):
    player = 'a' if side == 'c' else 'e'        # variables defined by the strategy
    free_vars = [v for v in range(1, qc.n + 1) if qc.qtype[v] != player]
    if len(free_vars) > limit:
        return None
    order = sorted(range(1, qc.n + 1), key=lambda v: (qc.block[v], v))
    for bits in itertools.product((False, True), repeat=len(free_vars)):
        val = dict(zip(free_vars, bits))
        memo = {}
        for v in order:
            if qc.qtype[v] != player:
                continue
            val[v] = None
            r = strategy.default.get(v, 0)
            for C, b in strategy.lists.get(v, []):
                if all(not lit_value(qc, l, val, memo) for l in C):
                    r = b
                    break
            val[v] = bool(r)
        out = lit_value(qc, qc.output, val, {})
        if out != (side == 't'):
            return False
    return True
