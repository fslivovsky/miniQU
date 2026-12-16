"""Streaming replay of QLRUP proofs: memory bounded by the live constraints.

`replay_qlrup_stream` replays the steps of one kind (clauses of a false formula, negated terms
of a true one; see qlrup.py) and, instead of building the explicit proof in memory,
  * writes the explicit Q-resolution steps to a QRP file with deletion lines
    (`d <step ids> 0`): the intermediate clauses of a chain are deleted right after the chain,
    and the step of a QLRUP constraint when the proof deletes it (reference counted, since
    one step can stand for several constraints);
  * collects the Balabanov-Jiang rules (decomposed convention, rightmost literal first) and the
    global order as they arise.
Only the clauses of live constraints are kept.  The proof is not trimmed here: trim the QLRUP
proof first (qlrup-trim).  Rules from reductions outside the cone of the empty clause are still
sound: every step of a valid derivation satisfies the invariant of the reconstruction.

`check_qrp_stream` re-validates such a file step by step, again keeping only live steps.
"""
from .proof import ProofError
from .qlrup import steps
from .strategy import Strategy


class StreamProof:
    def __init__(self, qbf, out):
        self.qbf = qbf
        self.f = out
        self.n = 0
        self.live = {}       # step -> frozenset (steps that are still referenced)
        self.refs = {}
        self.stats = dict(proof_steps=0, proof_inputs=0, proof_resolutions=0,
                          proof_reductions=0, proof_literals=0)
        self.empty = None
        self.rules = Strategy()
        for u in qbf.universals():
            self.rules.lists[u] = []
            self.rules.default[u] = 0
        self.pos = qbf.pos

    def _emit(self, lits, ants, tag=''):
        s = self.n + 1
        self.n = s
        ls = sorted(lits, key=lambda l: self.pos[abs(l)])
        self.f.write(f"{s} {' '.join(map(str, ls))}{' ' if ls else ''}0 "
                     f"{' '.join(map(str, ants))}{' ' if ants else ''}0{tag}\n")
        self.live[s] = lits
        self.refs[s] = 0
        self.stats['proof_steps'] += 1
        self.stats['proof_literals'] += len(lits)
        if not lits and self.empty is None:
            self.empty = s
        return s

    def input(self, lits, k):
        if any(-l in lits for l in lits):
            raise ProofError("tautological input clause")
        self.stats['proof_inputs'] += 1
        return self._emit(lits, (), f" i{k}")

    def resolve(self, a, b):
        A, B = self.live[a], self.live[b]
        clash = [l for l in A if -l in B]
        if len(clash) != 1:
            raise ProofError(f"resolution with {len(clash)} clashing literals")
        p = clash[0]
        if self.qbf.qtype.get(abs(p)) != 'e':
            raise ProofError("resolution on a universal pivot")
        R = (A - {p}) | (B - {-p})
        if any(-l in R for l in R):
            raise ProofError("tautological resolvent (long-distance)")
        self.stats['proof_resolutions'] += 1
        return self._emit(R, (a, b))

    def reduce_full(self, s, temp):
        """Reduce all reducible universal literals, rightmost first; one step (and one rule)
        per literal.  Intermediate steps are appended to `temp`."""
        q = self.qbf
        while True:
            C = self.live[s]
            if not C:
                return s
            m = max(C, key=lambda l: self.pos[abs(l)])
            if q.qtype.get(abs(m)) != 'a':
                return s
            R = C - {m}
            self.stats['proof_reductions'] += 1
            t = self._emit(R, (s,))
            u = abs(m)
            lst = self.rules.lists.setdefault(u, [])
            self.rules.order.append((u, len(lst), t - 1))
            lst.append((tuple(sorted(R, key=abs)), 0 if m > 0 else 1))
            temp.append(s)
            s = t

    def ref(self, s):
        self.refs[s] += 1

    def unref(self, s):
        self.refs[s] -= 1
        if self.refs[s] <= 0:
            self.delete([s])

    def delete(self, ss):
        ss = [s for s in ss if s in self.live and self.refs.get(s, 0) <= 0]
        if ss:
            for s in ss:
                del self.live[s]
                del self.refs[s]
            self.f.write(f"d {' '.join(map(str, ss))} 0\n")


def replay_qlrup_stream(qc, qbf, path, side, qrp_path):
    """Returns (strategy, info, stats).  Weakened originals are appended to qbf.clauses."""
    neg = side == 't'
    index = {}
    for i, c in enumerate(qbf.clauses, 1):
        index.setdefault(frozenset(c), i)
    info = dict(qlrup_originals=0, qlrup_derived=0, qlrup_other_kind=0, weakened_originals=0,
                skipped_premises=0, mismatches=0, qlrup_deletions=0, peak_live_steps=0)
    id2step = {}
    with open(qrp_path, 'w') as out:
        out.write(f"p qrp {qbf.nvars} 0\n")
        for qt, vs in qbf.blocks:
            out.write(f"{qt} {' '.join(map(str, vs))} 0\n")
        sp = StreamProof(qbf, out)
        for k, cid, t, gate, lits, ants in steps(path):
            if k in ('x', 'e', 'i'):
                raise ProofError(f"step '{k}' (lazy expansion) is not supported")
            if k == 'd':
                for d in (lits or ()):
                    if d in id2step:
                        info['qlrup_deletions'] += 1
                        sp.unref(id2step.pop(d))
                continue
            if t != side:
                info['qlrup_other_kind'] += 1
                continue
            C = frozenset(-l for l in lits) if neg else frozenset(lits)
            temp = []
            if k == 'o':
                info['qlrup_originals'] += 1
                if gate == 0:
                    ok = (-qc.output if neg else qc.output) in C
                else:
                    if gate not in qc.gates:
                        raise ProofError(f"original {cid}: {gate} is not a gate")
                    ok = any(set(c) <= C for c in qc.gate_clauses(gate))
                if not ok:
                    raise ProofError(f"original {cid} does not follow from gate {gate}")
                i = index.get(C)
                if i is None:
                    qbf.clauses.append(sorted(C, key=abs))
                    i = len(qbf.clauses)
                    index[C] = i
                    info['weakened_originals'] += 1
                cur = sp.reduce_full(sp.input(C, i), temp)
            else:
                info['qlrup_derived'] += 1
                if not ants:
                    raise ProofError(f"derived {cid} without antecedents")
                for a in ants:
                    if a not in id2step:
                        raise ProofError(f"derived {cid}: unknown antecedent {a}")
                cur = id2step[ants[0]]
                for a in ants[1:]:
                    other = id2step[a]
                    if not any(-l in sp.live[other] for l in sp.live[cur]):
                        info['skipped_premises'] += 1
                        continue
                    nxt = sp.resolve(cur, other)
                    temp.append(cur)      # deleted after the chain unless referenced
                    cur = sp.reduce_full(nxt, temp)
                if not sp.live[cur] <= C:
                    info['mismatches'] += 1
            if cid in id2step:            # an identifier reused without deletion
                sp.unref(id2step[cid])
            id2step[cid] = cur
            sp.ref(cur)
            sp.delete([s for s in temp if s != cur])
            info['peak_live_steps'] = max(info['peak_live_steps'], len(sp.live))
            if sp.empty is not None:
                break
        if sp.empty is None:
            raise ProofError("proof does not derive the empty " + ('term' if neg else 'clause'))
        out.write("r UNSAT\n")
    st = sp.stats
    st['res_red_ratio'] = (st['proof_resolutions'] / st['proof_reductions']
                           if st['proof_reductions'] else None)
    return sp.rules, info, st


def check_qrp_stream(path, qbf):
    """Re-validate a QRP file with deletion lines; keeps only live steps.  Returns stats."""
    live = {}
    n = 0
    empty = False
    peak = 0
    pos, depth, qtype = qbf.pos, qbf.depth, qbf.qtype
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t or t[0] in ('p', 'e', 'a', 'r', 'c'):
                continue
            if t[0] == 'd':
                for x in t[1:-1]:
                    live.pop(int(x), None)
                continue
            sid = int(t[0])
            if sid != n + 1:
                raise ProofError("non-consecutive step ids")
            n = sid
            z = t.index('0', 1)
            S = frozenset(int(x) for x in t[1:z])
            z2 = t.index('0', z + 1)
            ante = [int(x) for x in t[z + 1:z2]]
            for a in ante:
                if a not in live:
                    raise ProofError(f"step {sid}: antecedent {a} is not live")
            if any(-l in S for l in S):
                raise ProofError(f"step {sid}: tautology")
            if not ante:
                k = int(t[z2 + 1][1:])
                if S != frozenset(qbf.clauses[k - 1]):
                    raise ProofError(f"input step {sid} differs from clause {k}")
            elif len(ante) == 1:
                A = live[ante[0]]
                removed = A - S
                if not S <= A or not removed:
                    raise ProofError(f"bad reduction step {sid}")
                for l in removed:
                    if qtype.get(abs(l)) != 'a':
                        raise ProofError(f"step {sid}: reduction of an existential literal")
                    for m in S:
                        if qtype[abs(m)] == 'e' and depth[abs(m)] > depth[abs(l)]:
                            raise ProofError(f"illegal reduction in step {sid}")
            else:
                A, B = live[ante[0]], live[ante[1]]
                clash = [l for l in A if -l in B]
                if len(clash) != 1 or qtype.get(abs(clash[0])) != 'e':
                    raise ProofError(f"bad resolution step {sid}")
                p = clash[0]
                if (A - {p}) | (B - {-p}) != S:
                    raise ProofError(f"resolvent mismatch in step {sid}")
            live[sid] = S
            peak = max(peak, len(live))
            if not S:
                empty = True
    if not empty:
        raise ProofError("proof does not derive the empty clause")
    return dict(check_steps=n, check_peak_live=peak)
