"""Explicit Q-resolution proofs.

A proof is a list of steps; step i is (lits, antecedents):
  * ()          -- an input clause (index into the formula, stored separately),
  * (a,)        -- universal reduction of step a removing exactly the literals not in `lits`,
  * (a, b)      -- resolution of steps a and b on a single existential pivot.

The on-disk format is the QRP format (Niemetz et al.): after the prefix, one line per step
``id lits 0 antecedents 0`` with ids 1..n in topological order.

`replay_trace` turns a miniQU (-trace) trace into such a proof.  miniQU records, for a learned
clause, the conflict clause followed by the reasons it was resolved with, and reduces
implicitly; the replay reconstructs the chain, reducing after every resolution step (each
reduction removes one literal, rightmost first).  Every step is checked as it is created.
"""
from .qbf import QBF


class ProofError(Exception):
    pass


class Proof:
    def __init__(self, qbf: QBF):
        self.qbf = qbf
        self.lits = []     # step -> frozenset of literals
        self.ante = []     # step -> tuple of antecedents
        self.input_idx = {}  # step -> index of input clause (1-based)
        self.empty = None

    # -- construction (every step is checked) --------------------------------------------
    def add_input(self, clause, idx):
        s = frozenset(clause)
        if any(-l in s for l in s):
            raise ProofError("tautological input clause")
        self.lits.append(s)
        self.ante.append(())
        self.input_idx[len(self.lits) - 1] = idx
        return self._note(len(self.lits) - 1)

    def add_resolution(self, a, b):
        A, B = self.lits[a], self.lits[b]
        clash = [l for l in A if -l in B]
        if len(clash) != 1:
            raise ProofError(f"resolution with {len(clash)} clashing literals")
        p = clash[0]
        if self.qbf.qtype.get(abs(p)) != 'e':
            raise ProofError("resolution on a universal pivot")
        R = (A - {p}) | (B - {-p})
        if any(-l in R for l in R):
            raise ProofError("tautological resolvent (long-distance)")
        self.lits.append(R)
        self.ante.append((a, b))
        return self._note(len(self.lits) - 1)

    def add_reduction(self, a, lit):
        A = self.lits[a]
        if lit not in A or not self.qbf.is_univ(lit):
            raise ProofError("illegal reduction literal")
        u = abs(lit)
        for l in A:
            if self.qbf.qtype.get(abs(l)) == 'e' and self.qbf.depth[abs(l)] > self.qbf.depth[u]:
                raise ProofError("reduction blocked by existential literal")
        self.lits.append(A - {lit})
        self.ante.append((a,))
        return self._note(len(self.lits) - 1)

    def _note(self, s):
        if not self.lits[s] and self.empty is None:
            self.empty = s
        return s

    def reduce_full(self, s):
        """Reduce all reducible universal literals, one at a time, rightmost first."""
        pos = self.qbf.pos
        while True:
            C = self.lits[s]
            if not C:
                return s
            m = max(C, key=lambda l: pos[abs(l)])
            if not self.qbf.is_univ(m):
                return s
            s = self.add_reduction(s, m)

    # -- utilities ------------------------------------------------------------------------
    def cone(self, root=None):
        root = self.empty if root is None else root
        keep = set()
        stack = [root]
        while stack:
            s = stack.pop()
            if s in keep:
                continue
            keep.add(s)
            stack.extend(self.ante[s])
        return keep

    def trimmed(self):
        """The subproof deriving the empty clause (steps renumbered, order preserved)."""
        if self.empty is None:
            raise ProofError("no empty clause")
        keep = sorted(self.cone())
        new = Proof(self.qbf)
        m = {}
        for s in keep:
            m[s] = len(new.lits)
            new.lits.append(self.lits[s])
            new.ante.append(tuple(m[a] for a in self.ante[s]))
            if s in self.input_idx:
                new.input_idx[m[s]] = self.input_idx[s]
        new.empty = m[self.empty]
        return new

    def merged_reductions(self):
        """Equivalent proof in which every maximal chain of single-literal reductions whose
        intermediate clauses are used nowhere else becomes one multi-literal reduction (as
        produced by solvers that reduce all reducible literals at once)."""
        uses = [0] * len(self.lits)
        for A in self.ante:
            for a in A:
                uses[a] += 1
        new = Proof(self.qbf)
        m = {}
        for s, A in enumerate(self.ante):
            if len(A) == 1 and len(self.ante[A[0]]) == 1 and uses[A[0]] == 1 and A[0] != self.empty:
                # extend the reduction that produced the antecedent
                t = m[A[0]]
                new.lits[t] = self.lits[s]
                m[s] = t
                continue
            m[s] = len(new.lits)
            new.lits.append(self.lits[s])
            new.ante.append(tuple(m[a] for a in A))
            if s in self.input_idx:
                new.input_idx[m[s]] = self.input_idx[s]
        new.empty = m[self.empty]
        return new

    def stats(self):
        nres = sum(1 for a in self.ante if len(a) == 2)
        nred = sum(1 for a in self.ante if len(a) == 1)
        nin = sum(1 for a in self.ante if len(a) == 0)
        return dict(proof_steps=len(self.lits), proof_inputs=nin, proof_resolutions=nres,
                    proof_reductions=nred,
                    proof_literals=sum(len(c) for c in self.lits),
                    res_red_ratio=(nres / nred if nred else None))

    # -- I/O ------------------------------------------------------------------------------
    def write_qrp(self, path):
        q = self.qbf
        with open(path, 'w') as f:
            f.write(f"p qrp {q.nvars} {len(self.lits)}\n")
            for qt, vs in q.blocks:
                f.write(f"{qt} {' '.join(map(str, vs))} 0\n")
            for s, (C, A) in enumerate(zip(self.lits, self.ante)):
                lits = sorted(C, key=lambda l: q.pos[abs(l)])
                if not A:
                    f.write(f"{s+1} {' '.join(map(str, lits))} 0 0 i{self.input_idx[s]}\n")
                else:
                    f.write(f"{s+1} {' '.join(map(str, lits))} 0 {' '.join(str(a+1) for a in A)} 0\n")
            f.write(f"r UNSAT\n")


def read_qrp(path, qbf: QBF, check=True):
    """Read a QRP proof; with check=True every step is re-validated against `qbf`.

    Input steps must carry the 'i<k>' annotation written by `write_qrp` and equal (as sets)
    input clause k."""
    pr = Proof(qbf)
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t or t[0] in ('p', 'e', 'a', 'r', 'c'):
                continue
            sid = int(t[0]) - 1
            if sid != len(pr.lits):
                raise ProofError("non-consecutive step ids")
            z = t.index('0', 1)
            lits = [int(x) for x in t[1:z]]
            z2 = t.index('0', z + 1)
            ante = [int(x) - 1 for x in t[z + 1:z2]]
            if any(a >= sid or a < 0 for a in ante):
                raise ProofError("antecedent does not precede step")
            S = frozenset(lits)
            if not ante:
                k = int(t[z2 + 1][1:])
                orig = frozenset(qbf.clauses[k - 1])
                if check and S != orig:
                    raise ProofError(f"input step {sid+1} differs from clause {k}")
                pr.add_input(lits, k)
            elif len(ante) == 1:
                removed = pr.lits[ante[0]] - S
                if check and (not S <= pr.lits[ante[0]] or not removed):
                    raise ProofError(f"bad reduction step {sid+1}")
                # validate as a sequence of single-literal reductions (rightmost first)
                s = ante[0]
                if check:
                    cur = pr.lits[s]
                    for l in sorted(removed, key=lambda l: -qbf.pos[abs(l)]):
                        if not qbf.is_univ(l):
                            raise ProofError("reduction of existential literal")
                        for m in cur:
                            if qbf.qtype[abs(m)] == 'e' and qbf.depth[abs(m)] > qbf.depth[abs(l)]:
                                raise ProofError(f"illegal reduction in step {sid+1}")
                        cur = cur - {l}
                pr.lits.append(S)
                pr.ante.append(tuple(ante))
                pr._note(sid)
            else:
                if check:
                    s = pr.add_resolution(*ante)
                    if pr.lits[s] != S:
                        raise ProofError(f"resolvent mismatch in step {sid+1}")
                else:
                    pr.lits.append(S)
                    pr.ante.append(tuple(ante))
                    pr._note(sid)
    if pr.empty is None:
        raise ProofError("proof does not derive the empty clause")
    return pr


def replay_trace(qbf: QBF, trace_path, stop_at_empty=True):
    """Build an explicit Q-resolution proof from a miniQU trace. Returns (proof, info)."""
    pr = Proof(qbf)
    id2step = {}
    units = {}  # literal -> step of a unit clause (used to repair root-level simplifications)
    info = dict(trace_clauses=0, trace_terms=0, unit_repairs=0, skipped_premises=0,
                mismatches=0)
    by_lits = {}  # literal set (as given and reduced) -> step, for traces listing originals
    for i, c in enumerate(qbf.clauses, 1):
        s = set(c)
        if any(-l in s for l in s):
            continue
        st0 = pr.add_input(sorted(s), i)
        st = pr.reduce_full(st0)
        id2step[i] = st
        by_lits.setdefault(pr.lits[st0], st)
        by_lits.setdefault(pr.lits[st], st)
        if len(pr.lits[st]) == 1:
            units.setdefault(next(iter(pr.lits[st])), st)
        if pr.empty is not None and stop_at_empty:
            return pr, info
    with open(trace_path) as f:
        for line in f:
            t = line.split()
            if not t:
                continue
            cid, ctype = int(t[0]), int(t[1])
            if ctype != 0:
                info['trace_terms'] += 1
                continue
            info['trace_clauses'] += 1
            z = t.index('0', 2)
            recorded = frozenset(int(x) for x in t[2:z])
            prem = [int(x) for x in t[z + 1:] if x != '0']
            if not prem:
                # an original clause listed in the trace (format of the CaDiCaL-style rewrite;
                # its ids are its own): find the input clause with these literals
                if recorded in by_lits:
                    id2step[cid] = by_lits[recorded]
                    info['listed_originals'] = info.get('listed_originals', 0) + 1
                    continue
                raise ProofError(f"trace clause {cid} without premises is no input clause")
            for p in prem:
                if p not in id2step:
                    raise ProofError(f"trace clause {cid}: unknown premise {p}")
            cur = id2step[prem[0]]
            for p in prem[1:]:
                other = id2step[p]
                clash = [l for l in pr.lits[cur] if -l in pr.lits[other]]
                if not clash:
                    info['skipped_premises'] += 1
                    continue
                cur = pr.reduce_full(pr.add_resolution(cur, other))
            # repair literals removed by untraced root-level simplification
            while not pr.lits[cur] <= recorded:
                extra = [l for l in pr.lits[cur] - recorded if -l in units]
                if not extra:
                    break
                cur = pr.reduce_full(pr.add_resolution(cur, units[-extra[0]]))
                info['unit_repairs'] += 1
            if not pr.lits[cur] <= recorded:
                info['mismatches'] += 1
            id2step[cid] = cur
            if len(pr.lits[cur]) == 1:
                units.setdefault(next(iter(pr.lits[cur])), cur)
            if pr.empty is not None and stop_at_empty:
                break
    if pr.empty is None:
        raise ProofError("trace does not derive the empty clause")
    return pr, info
