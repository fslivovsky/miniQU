"""Explicit Q-resolution proofs from QLRUP proofs of miniQU (QCIR input).

For a false formula the clause steps are replayed on `qcir.pcnf(qc, 'c')`; for a true formula
the term steps, negated, are replayed on the dual `qcir.pcnf(qc, 't')` (a term T of the formula
is the clause -T of the dual; term resolution and existential reduction become clause
resolution and universal reduction).  Steps of the other kind are ignored.

  o <id> <c|t> <gate> <lits> 0     original: must contain a Tseitin clause of the gate (or the
                                   output literal); an exact match is an input clause, a strict
                                   superset is added to the matrix as a weakened original
  <id> <c|t> <lits> 0 <ids> 0      derived: chain replayed with reduction after every step
  d <ids> 0                        ignored
  x / e / i                        lazy expansion: not supported (ProofError)

Resolution on universal pivots (QU-resolution, --mode=1) is rejected.  A derived clause may be
smaller than the one in the proof (reduction after every step); every later step then uses the
smaller clause, which keeps the derivation valid.  A derived clause that is *not* contained in
the proof's clause means the solver reduced more than the prefix allows (dependencies by cones)
and is counted as a mismatch.
"""
from .proof import Proof, ProofError
from .qbf import QBF


def _text_steps(path):
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t or t[0].startswith('#'):
                continue
            k = t[0]
            if k == 'o':
                z = t.index('0', 4)
                yield ('o', int(t[1]), t[2], int(t[3]), [int(x) for x in t[4:z]], None)
            elif k == 'd':
                yield ('d', None, None, None, [int(x) for x in t[1:] if x != '0'], None)
            elif k in ('x', 'e', 'i'):
                yield (k, None, None, None, None, None)
            else:
                z = t.index('0', 2)
                z2 = t.index('0', z + 1)
                yield ('a', int(t[0]), t[1], None, [int(x) for x in t[2:z]],
                       [int(x) for x in t[z + 1:z2]])


def _binary_steps(path):
    data = open(path, 'rb').read()
    if not data.startswith(b'QLRUPb1\n'):
        raise ProofError("not a binary QLRUP proof")
    pos = 8
    n = len(data)

    def num():
        nonlocal pos
        x, sh = 0, 0
        while True:
            b = data[pos]
            pos += 1
            x |= (b & 0x7f) << sh
            sh += 7
            if not b & 0x80:
                return x

    def lits():
        out = []
        while True:
            x = num()
            if x == 0:
                return out
            out.append(-(x >> 1) if x & 1 else x >> 1)

    def nums():
        out = []
        while True:
            x = num()
            if x == 0:
                return out
            out.append(x)
    while pos < n:
        k = chr(data[pos])
        pos += 1
        if k == 'o':
            cid, t, g = num(), num(), num()
            yield ('o', cid, 'ct'[t], g, lits(), None)
        elif k == 'a':
            cid, t = num(), num()
            ls = lits()
            yield ('a', cid, 'ct'[t], None, ls, nums())
        elif k == 'd':
            yield ('d', None, None, None, nums(), None)
        else:
            raise ProofError(f"step '{k}' (lazy expansion) is not supported")


def steps(path):
    with open(path, 'rb') as f:
        head = f.read(8)
    return _binary_steps(path) if head == b'QLRUPb1\n' else _text_steps(path)


def replay_qlrup(qc, qbf: QBF, path, side):
    """Returns (proof, info); `qbf` must be qcir.pcnf(qc, side). Weakened originals are
    appended to qbf.clauses (the caller writes the matrix after the replay)."""
    neg = side == 't'
    index = {}
    for i, c in enumerate(qbf.clauses, 1):
        index.setdefault(frozenset(c), i)
    pr = Proof(qbf)
    id2step = {}
    info = dict(qlrup_originals=0, qlrup_derived=0, qlrup_other_kind=0, weakened_originals=0,
                skipped_premises=0, mismatches=0)
    for k, cid, t, gate, lits, ants in steps(path):
        if k in ('x', 'e', 'i'):
            raise ProofError(f"step '{k}' (lazy expansion) is not supported")
        if k == 'd':
            continue
        if t != side:
            info['qlrup_other_kind'] += 1
            continue
        C = frozenset(-l for l in lits) if neg else frozenset(lits)
        if k == 'o':
            info['qlrup_originals'] += 1
            if gate == 0:
                out = -qc.output if neg else qc.output
                ok = out in C
            else:
                if gate not in qc.gates:
                    raise ProofError(f"original {cid}: {gate} is not a gate")
                ok = any(set(c) <= C for c in qc.gate_clauses(gate))
            if not ok:
                raise ProofError(f"original {cid} does not follow from gate {gate}")
            if any(-l in C for l in C):
                raise ProofError(f"original {cid} is tautological")
            i = index.get(C)
            if i is None:
                qbf.clauses.append(sorted(C, key=abs))
                i = len(qbf.clauses)
                index[C] = i
                info['weakened_originals'] += 1
            id2step[cid] = pr.reduce_full(pr.add_input(sorted(C, key=abs), i))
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
                if not any(-l in pr.lits[other] for l in pr.lits[cur]):
                    info['skipped_premises'] += 1
                    continue
                cur = pr.reduce_full(pr.add_resolution(cur, other))
            if not pr.lits[cur] <= C:
                info['mismatches'] += 1
            id2step[cid] = cur
        if pr.empty is not None:
            break
    if pr.empty is None:
        raise ProofError("proof does not derive the empty " + ('term' if neg else 'clause'))
    return pr, info
