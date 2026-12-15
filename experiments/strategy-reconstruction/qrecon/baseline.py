r"""Baseline: validate a strategy by a monolithic SAT call on  F  /\  Tseitin(strategy).

B0: plain Tseitin encoding of the decision lists as if-then-else chains.
B1: the same after simplifying the lists:
      - a rule whose clause C_j contains the clause C_i of an earlier rule never fires (removed);
      - rules after a rule with an empty clause (which always fires) are removed;
      - trailing rules whose output equals the default are removed;
      - runs of consecutive rules with the same output share one OR gate;
      - identical conditions share one gate (structural hashing, across all lists).
The universal variable itself is the output of its chain, so F is used unchanged.
"""
import time

from .sat import new_solver, solver_stats


class Encoder:
    def __init__(self, nvars):
        self.top = nvars
        self.clauses = []
        self.true = self.fresh()
        self.clauses.append([self.true])
        self.and_cache = {}

    def fresh(self):
        self.top += 1
        return self.top

    def cond(self, C, share):
        """Literal equivalent to 'every literal of C is false'."""
        if not C:
            return self.true
        if len(C) == 1:
            return -next(iter(C))
        key = frozenset(C)
        if share and key in self.and_cache:
            return self.and_cache[key]
        a = self.fresh()
        for l in C:
            self.clauses.append([-a, -l])
        self.clauses.append([a] + list(C))
        if share:
            self.and_cache[key] = a
        return a

    def define_or(self, out, ins):
        """out <-> OR(ins)."""
        self.clauses.append([-out] + ins)
        for i in ins:
            self.clauses.append([out, -i])

    def define_and(self, out, ins):
        self.clauses.append([out] + [-i for i in ins])
        for i in ins:
            self.clauses.append([-out, i])


def simplify_list(rules, default):
    out = []
    occ = {}  # literal -> indices of kept rules containing it
    for C, b in rules:
        cnt = {}
        for l in C:
            for i in occ.get(l, ()):
                cnt[i] = cnt.get(i, 0) + 1
        if any(cnt[i] == len(out[i][0]) for i in cnt):
            continue  # an earlier rule fires whenever this one would: never fires
        for l in C:
            occ.setdefault(l, []).append(len(out))
        out.append((C, b))
        if not C:
            break
    while out and out[-1][1] == default and out[-1][0]:
        out.pop()
    if out and not out[-1][0]:
        default = out[-1][1]
        out.pop()
        while out and out[-1][1] == default:
            out.pop()
    return out, default


def encode(qbf, strategy, simplified=False):
    enc = Encoder(qbf.nvars)
    for u, rules in strategy.lists.items():
        d = strategy.default.get(u, 0)
        if simplified:
            rules, d = simplify_list(rules, d)
            groups = []
            for C, b in rules:
                if groups and groups[-1][1] == b:
                    groups[-1][0].append(C)
                else:
                    groups.append(([C], b))
        else:
            groups = [([C], b) for C, b in rules]
        nxt = enc.true if d else -enc.true
        for k in range(len(groups) - 1, -1, -1):
            Cs, b = groups[k]
            conds = [enc.cond(C, simplified) for C in Cs]
            out = u if k == 0 else enc.fresh()
            if b:   # out <-> conds v nxt
                enc.define_or(out, conds + [nxt])
            else:   # out <-> -conds /\ nxt
                enc.define_and(out, [-c for c in conds] + [nxt])
            nxt = out
        if not groups:  # constant strategy
            enc.clauses.append([u] if d else [-u])
    return enc


def validate_direct(qbf, strategy, simplified=False, solver_name='cadical195'):
    t0 = time.perf_counter()
    enc = encode(qbf, strategy, simplified)
    t1 = time.perf_counter()
    s = new_solver(solver_name)
    for c in qbf.clauses:
        s.add_clause(c)
    for c in enc.clauses:
        s.add_clause(c)
    t2 = time.perf_counter()
    res = s.solve()
    t3 = time.perf_counter()
    st = solver_stats(s)
    s.delete()
    return dict(status='VALID' if not res else 'INVALID',
                enc_vars=enc.top, enc_aux_vars=enc.top - qbf.nvars,
                enc_clauses=len(enc.clauses) + len(qbf.clauses),
                enc_time=t1 - t0, load_time=t2 - t1, sat_time=t3 - t2,
                sat_calls=1, **st)
