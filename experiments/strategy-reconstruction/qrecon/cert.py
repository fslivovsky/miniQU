r"""Checker for reconstruction certificates.

A certificate is a sequence of lines
  l <lits> 0          a lemma: must follow from the current database by unit propagation (RUP)
  a <v> <lits> 0      definition v <-> AND(lits) of a fresh variable v (selectors of batched
  o <v> <lits> 0      checks); v <-> OR(lits).  v must not occur in the formula, the decision
                      lists or any earlier line.  Definitions preserve the satisfiability of
                      F /\ G /\ database (and do not change its consequences on old variables).
  u <u> <j> ... 0     apply rules j of the lists of universals u (all sharing one clause C):
                      each j must be unprocessed, and every earlier unprocessed rule of u
                      with the other output must have a condition incompatible with j's
                      (in particular j may be the first unprocessed rule), the premise
                      C v l_u v ... must be RUP, then C is added
The certificate is accepted if the database contains the empty clause by RUP at the end
(the line 'l 0').  The decision lists and their dependencies are checked against the formula.
Unit propagation is done by a different solver (MiniSat 2.2 via PySAT) than the one that
produced the certificate.
"""
import time

from pysat.solvers import Solver


def check_certificate(qbf, strategy, path, solver='minisat22'):
    t0 = time.perf_counter()
    err = strategy.check_dependencies(qbf)
    if err:
        return dict(cert_ok=False, cert_error=err)
    s = Solver(name=solver, bootstrap_with=qbf.clauses)
    processed = {u: set() for u in strategy.lists}
    seen = set(range(1, qbf.nvars + 1)) | set(strategy.lists)
    seen |= {abs(l) for r in strategy.lists.values() for C, _ in r for l in C}
    lemmas = 0
    done = False

    def rup(P):
        ok, _ = s.propagate(assumptions=[-l for l in P])
        return not ok

    with open(path) as f:
        for n, line in enumerate(f, 1):
            t = line.split()
            if not t:
                continue
            if t[0] == 'l':
                C = [int(x) for x in t[1:-1]]
                seen.update(abs(l) for l in C)
                if not rup(C):
                    return dict(cert_ok=False, cert_error=f"line {n}: lemma not RUP")
                if not C:
                    done = True
                    break
                s.add_clause(C)
                lemmas += 1
            elif t[0] in ('a', 'o'):
                v = int(t[1])
                ls = [int(x) for x in t[2:-1]]
                if v <= 0 or v in seen:
                    return dict(cert_ok=False, cert_error=f"line {n}: defined variable not fresh")
                seen.add(v)
                seen.update(abs(l) for l in ls)
                if t[0] == 'a':
                    s.add_clause([v] + [-l for l in ls])
                    for l in ls:
                        s.add_clause([-v, l])
                else:
                    s.add_clause([-v] + ls)
                    for l in ls:
                        s.add_clause([v, -l])
            elif t[0] == 'u':
                xs = [int(x) for x in t[1:-1]]
                us = list(zip(xs[0::2], xs[1::2]))
                C = None
                P = set()
                for u, j in us:
                    rules = strategy.lists.get(u, [])
                    if u not in processed or j >= len(rules) or j in processed[u]:
                        return dict(cert_ok=False, cert_error=f"line {n}: no such rule")
                    Cu, b = rules[j]
                    # every earlier unprocessed rule with the other output must be unable to
                    # fire together with this one (in the list order this is vacuous)
                    for i in range(j):
                        if i not in processed[u] and rules[i][1] != b and \
                                not any(-l in Cu for l in rules[i][0]):
                            return dict(cert_ok=False, cert_error=f"line {n}: rule out of order")
                    if C is not None and Cu != C:
                        return dict(cert_ok=False, cert_error=f"line {n}: clauses differ")
                    C = Cu
                    P.add(u if b == 0 else -u)
                P |= C
                if any(-l in P for l in P) or not rup(P):
                    return dict(cert_ok=False, cert_error=f"line {n}: premise not RUP")
                for u, j in us:
                    processed[u].add(j)
                if not C:
                    done = True
                    break
                s.add_clause(list(C))
    s.delete()
    if not done:
        return dict(cert_ok=False, cert_error="no empty clause")
    return dict(cert_ok=True, cert_check_time=time.perf_counter() - t0)
