r"""Validating decision-list strategies by reconstructing the universal-reduction steps.

A rule (C, b) of the list of u stands for the reduction  C v l --> C  where l is the literal on u
that is false under u = b (l = u if b = 0, l = -u if b = 1).  The database starts as the matrix
F; a rule is *processed* by checking that the database implies its premise C v l and then
adding C.  Invariant: every clause in the database is implied by F /\ G, where G defines the
universal variables by their decision lists (see doc/report.md for the argument).  Rules of
one list are processed in list order.  If the database becomes unsatisfiable, the strategy is
winning (its dependencies having been checked first).

Options (see CONFIGS):
  order          'global' (R0: the extraction order is supplied) or 'greedy' (R1+)
  rup_first      try unit propagation before a CDCL call
  rup_saturation process all rules whose premise is RUP before any CDCL call; return to
                 saturation after every CDCL success
  cache          keep the countermodel of a failed check until an added clause falsifies it
  schedule       order of candidates for CDCL checks: rr | short | unassigned | invalidated
  early_term     detect unsatisfiability of the database by unit propagation after each
                 added clause (otherwise only once all lists are exhausted / no progress)
  group          if a premise fails, retry with all list heads that share its clause C
                 (needed for the 'simultaneous' extraction convention)
  batch          check all candidate premises in one call using selector variables
  incremental    False: every CDCL check uses a fresh solver (no learned clauses kept)
"""
import time

from .sat import new_solver, solver_stats
from .up import UP

CONFIGS = {
    'R0': dict(order='global'),
    'R0+': dict(order='global', rup_first=True, early_term=True),
    'R1': dict(order='greedy'),
    'R2': dict(order='greedy', rup_first=True),
    'R3': dict(order='greedy', rup_first=True, rup_saturation=True),
    'R4': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True),
    'R4-noET': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True,
                    early_term=False),
    'R4-noinc': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True,
                     incremental=False),
    'R5-short': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True,
                     schedule='short'),
    'R5-unassigned': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True,
                          schedule='unassigned'),
    'R5-invalidated': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True,
                           schedule='invalidated'),
    'R4-nogroup': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True,
                       group=False),
    'R6-batch': dict(order='greedy', rup_first=True, rup_saturation=True, cache=True,
                     batch=True),
}

DEFAULTS = dict(order='greedy', rup_first=False, rup_saturation=False, cache=False,
                schedule='rr', early_term=True, group=True, batch=False, incremental=True,
                solver='cadical195', cert=None, deadline=None)


class Timeout(Exception):
    pass


class Reconstructor:
    def __init__(self, qbf, strategy, **opts):
        o = dict(DEFAULTS)
        o.update(opts)
        if o['cert'] and not o['incremental']:
            raise ValueError('certificates require incremental solving')
        self.o = o
        self.qbf = qbf
        self.st = strategy
        self.lists = {u: rules for u, rules in strategy.lists.items() if rules}
        self.head = {u: 0 for u in self.lists}
        self.db = [list(c) for c in qbf.clauses]
        self.top = max([qbf.nvars] + [abs(l) for c in qbf.clauses for l in c])
        self.solver = new_solver(o['solver'], self.db, with_proof=bool(o['cert']))
        # RUP checks use a separate unit-propagation engine over exactly the database (matrix
        # and added clauses, no learned clauses of the CDCL solver)
        self.up = UP(self.db)
        self.unsat = False
        self.cache = {}          # u -> set of true literals of a countermodel for head of u
        self.invalidated_at = {}  # u -> counter value of the last cache invalidation
        self.clock = 0
        self.counterexample = None
        self.cert = [] if o['cert'] else None
        self.proof_ptr = 0
        self.n = dict(sat_calls=0, sat_success=0, failed_checks=0, rup_calls=0,
                      rup_success=0, cache_hits=0, group_success=0, batch_calls=0,
                      clauses_added=0, rules_processed=0, et_checks=0,
                      fresh_conflicts=0, fresh_decisions=0, fresh_propagations=0)
        self.t_sat = 0.0
        self.t_up = 0.0

    # ----------------------------------------------------------------------------------
    @staticmethod
    def premise(u, rule):
        C, b = rule
        return C | {u if b == 0 else -u}

    def legal(self, u, C):
        return all(self.qbf.left_of(abs(l), u) for l in C)

    def _tick(self):
        if self.o['deadline'] and time.perf_counter() > self.o['deadline']:
            raise Timeout()

    def rup(self, P):
        self.n['rup_calls'] += 1
        t = time.perf_counter()
        ok = self.up.rup(P)
        self.t_up += time.perf_counter() - t
        if ok:
            self.n['rup_success'] += 1
            return True
        return False

    def cdcl(self, P, assumptions=None):
        """Returns (entailed, model-or-None)."""
        self._tick()
        assumptions = [-l for l in P] if assumptions is None else assumptions
        self.n['sat_calls'] += 1
        t = time.perf_counter()
        if self.o['incremental']:
            res = self.solver.solve(assumptions=assumptions)
            model = self.solver.get_model() if res else None
        else:
            s = new_solver(self.o['solver'], self.db)
            res = s.solve(assumptions=assumptions)
            model = s.get_model() if res else None
            st = solver_stats(s)
            for k in ('conflicts', 'decisions', 'propagations'):
                self.n['fresh_' + k] += st[k]
            s.delete()
        self.t_sat += time.perf_counter() - t
        if res:
            self.n['failed_checks'] += 1
            return False, model
        self.n['sat_success'] += 1
        self._log_proof()
        return True, None

    def _log_proof(self):
        """Append the lemmas the solver has logged since the last call (binary DRAT, read
        incrementally from PySAT's proof file; deletions are ignored)."""
        if self.cert is None:
            return
        import pysolvers
        sv = self.solver.solver
        pysolvers.flushpr(sv.prfp)
        f = sv.prfile
        f.seek(self.proof_ptr)
        data = f.read()
        k, n = 0, len(data)
        while k < n:
            kind = data[k]
            k += 1
            lits = []
            while True:
                x, sh = 0, 0
                while True:
                    b = data[k]
                    k += 1
                    x |= (b & 0x7f) << sh
                    sh += 7
                    if not b & 0x80:
                        break
                if x == 0:
                    break
                lits.append(-(x >> 1) if x & 1 else x >> 1)
            if kind == 0x61:  # 'a'
                self.cert.append('l ' + ' '.join(map(str, lits)) + ' 0')
        self.proof_ptr += n

    def entailed(self, u, P, allow_full=True, use_rup=None):
        """Check DB |= P for the head rule of u (with caching)."""
        if self.o['cache'] and u in self.cache:
            self.n['cache_hits'] += 1
            return False
        use_rup = self.o['rup_first'] if use_rup is None else use_rup
        if use_rup and self.rup(P):
            return True
        if not allow_full:
            return False
        ok, model = self.cdcl(P)
        if not ok:
            if self.o['cache']:
                self.cache[u] = set(model)
            if self.counterexample is None:
                self.counterexample = dict(u=u, rule=self.head[u], premise=sorted(P, key=abs),
                                           model=model[:self.qbf.nvars])
        return ok

    def add(self, us, C):
        """Add conclusion C justified by the head rules of the lists us; advance them."""
        C = list(C)
        if self.cert is not None:
            self.cert.append('u ' + ' '.join(f"{u} {self.head[u]}" for u in us) + ' 0')
        self.solver.add_clause(C)
        self.up.add(C)
        self.db.append(C)
        self.n['clauses_added'] += 1
        for u in us:
            self.head[u] += 1
            self.n['rules_processed'] += 1
            self.cache.pop(u, None)
            self.counterexample = None
        if self.o['cache'] and self.cache:
            self.clock += 1
            for v in [v for v, m in self.cache.items() if all(-l in m for l in C)]:
                del self.cache[v]
                self.invalidated_at[v] = self.clock
        if not C:
            self.unsat = True
        elif self.o['early_term']:
            self.n['et_checks'] += 1
            if self.up.inconsistent():
                self.unsat = True

    def active(self):
        return [u for u in self.lists if self.head[u] < len(self.lists[u])]

    def rule(self, u):
        return self.lists[u][self.head[u]]

    # ----------------------------------------------------------------------------------
    def try_rule(self, u, allow_full=True, use_rup=None):
        C, b = self.rule(u)
        if not self.legal(u, C):
            raise IllegalRule(u, self.head[u])
        if self.entailed(u, self.premise(u, (C, b)), allow_full, use_rup):
            self.add([u], C)
            return True
        if allow_full and self.o['group']:
            group = [v for v in self.active() if v != u and self.rule(v)[0] == C]
            if group:
                group = [u] + group
                P = set(C) | {v if self.rule(v)[1] == 0 else -v for v in group}
                if not any(-l in P for l in P):
                    ok, _ = self.cdcl(P)
                    if ok:
                        self.n['group_success'] += 1
                        self.add(group, C)
                        return True
        return False

    def schedule(self, cands):
        s = self.o['schedule']
        if s == 'rr':
            return cands
        if s == 'short':
            return sorted(cands, key=lambda u: len(self.rule(u)[0]))
        if s == 'invalidated':
            # lists whose countermodel was invalidated most recently first, then untested ones,
            # lists with a valid countermodel last
            return sorted(cands, key=lambda u: (u in self.cache, -self.invalidated_at.get(u, -1)))
        if s == 'unassigned':
            rv = self.up.root_value

            def score(u):
                vals = [rv(l) for l in self.premise(u, self.rule(u))]
                if 1 in vals:
                    return 0
                return sum(1 for v in vals if v == 0)
            return sorted(cands, key=score)
        raise ValueError(s)

    def run_global(self):
        groups = []
        for u, j, s in self.st.order:
            if groups and groups[-1][0] == s:
                groups[-1][1].append((u, j))
            else:
                groups.append((s, [(u, j)]))
        for s, entries in groups:
            if self.unsat:
                break
            us = []
            for u, j in entries:
                if self.head.get(u) != j:
                    return 'ORDER_MISMATCH'
                us.append(u)
            C = self.rule(us[0])[0]
            if any(self.rule(u)[0] != C for u in us):
                return 'ORDER_MISMATCH'
            for u in us:
                if not self.legal(u, C):
                    raise IllegalRule(u, self.head[u])
            P = set(C) | {u if self.rule(u)[1] == 0 else -u for u in us}
            ok = self.o['rup_first'] and self.rup(P)
            if not ok:
                ok, model = self.cdcl(P)
                if not ok:
                    self.counterexample = dict(u=us, rule=entries, premise=sorted(P, key=abs),
                                               model=model[:self.qbf.nvars])
                    return 'RECONSTRUCTION_FAILURE'
            self.add(us, C)
        return self.finish()

    def finish(self):
        if self.unsat:
            return 'SUCCESS'
        ok, _ = self.cdcl([], assumptions=[])
        if ok:
            self.unsat = True
            return 'SUCCESS'
        return 'RECONSTRUCTION_FAILURE'

    def batch_round(self, cands):
        """Check all candidate premises with one call.

        Fresh selector variables are *defined*: sel_u <-> not P_u and act <-> OR sel_u (definitions
        of fresh variables preserve satisfiability and need never be removed).  Solving under
        the assumption act: UNSAT means every candidate premise is entailed (after learning
        -act, each premise is RUP via its definition); a model falsifies some premises, which get
        the model as cached countermodel, and the rest is checked again."""
        cands = [u for u in cands if u not in self.cache]
        while cands:
            self._tick()
            self.n['batch_calls'] += 1
            defs = []
            sels = []
            for u in cands:
                self.top += 1
                sels.append(self.top)
                P = sorted(self.premise(u, self.rule(u)), key=abs)
                defs.append(('a', self.top, [-l for l in P]))
            self.top += 1
            act = self.top
            defs.append(('o', act, sels))
            if self.cert is not None:
                self._log_proof()   # the solver logs simplified added clauses: definitions first
                self.cert.extend(f"{k} {v} {' '.join(map(str, ls))} 0" for k, v, ls in defs)
            for k, v, ls in defs:
                if k == 'a':
                    cls = [[v] + [-l for l in ls]] + [[-v, l] for l in ls]
                else:
                    cls = [[-v] + ls] + [[v, -l] for l in ls]
                for c in cls:   # (not added to the UP engine: only CDCL uses selectors)
                    self.solver.add_clause(c)
            ok, model = self.cdcl([], assumptions=[act])
            if ok:
                self.solver.add_clause([-act])
                if self.cert is not None:
                    self.cert.append(f'l {-act} 0')
                for u in cands:
                    self.add([u], self.rule(u)[0])
                return True
            m = set(model)
            failed = [u for u in cands if all(-l in m for l in self.premise(u, self.rule(u)))]
            for u in failed:
                self.cache[u] = m
            cands = [u for u in cands if u not in failed]
        return False

    def run_greedy(self):
        while True:
            self._tick()
            if self.unsat:
                return 'SUCCESS'
            act = self.active()
            if not act:
                return self.finish()
            progress = False
            if self.o['rup_saturation']:
                again = True
                while again and not self.unsat:
                    again = False
                    for u in self.active():
                        if self.unsat:
                            break
                        if self.try_rule(u, allow_full=False, use_rup=True):
                            again = progress = True
                if self.unsat:
                    continue
                if self.o['batch']:
                    if self.batch_round(self.schedule(self.active())):
                        progress = True
                else:
                    for u in self.schedule(self.active()):
                        if self.try_rule(u, use_rup=False):
                            progress = True
                            break   # back to RUP saturation
            else:
                for u in self.schedule(self.active()):
                    if self.unsat:
                        break
                    if self.try_rule(u):
                        progress = True
            if not progress and not self.unsat:
                return self.finish()

    def run(self):
        t0 = time.perf_counter()
        err = self.st.check_dependencies(self.qbf)
        status = None
        if err:
            status = 'ILLEGAL_DEPENDENCY'
        else:
            try:
                status = self.run_global() if self.o['order'] == 'global' else self.run_greedy()
            except IllegalRule:
                status = 'ILLEGAL_DEPENDENCY'
            except Timeout:
                status = 'TIMEOUT'
        t1 = time.perf_counter()
        total_rules = sum(len(r) for r in self.lists.values())
        res = dict(status=status, time=t1 - t0, solver_time=self.t_sat, up_time=self.t_up,
                   up_propagations=self.up.props(), **self.n,
                   rules_total=total_rules,
                   rules_processed_frac=(self.n['rules_processed'] / total_rules if total_rules else 1.0),
                   rup_frac=(self.n['rup_success'] / max(1, self.n['rup_success'] + self.n['sat_success'])),
                   **solver_stats(self.solver))
        if not self.o['incremental']:
            for k in ('conflicts', 'decisions', 'propagations'):
                res[k] += self.n['fresh_' + k]
        if status == 'SUCCESS' and self.cert is not None:
            self._log_proof()
            self.cert.append('l 0')
            res['cert_lines'] = len(self.cert)
            res['cert_lemmas'] = sum(1 for x in self.cert if x.startswith('l'))
            res['cert_literals'] = sum(len(x.split()) - 2 for x in self.cert if x.startswith('l'))
            with open(self.o['cert'], 'w') as f:
                f.write('\n'.join(self.cert) + '\n')
        if status == 'RECONSTRUCTION_FAILURE' and self.counterexample:
            res['counterexample'] = self.counterexample
        self.solver.delete()
        return res


class IllegalRule(Exception):
    pass
