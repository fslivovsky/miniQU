"""QCIR formulas as prenex CNF over the variables of QLRUP proofs.

Numbering (doc/proof-format.md of miniQU): the quantified variables are 1..n in the order of
the quantifier statements (free, exists, forall); the gates are n+1, n+2, ... in the order of
their definitions, where `g = xor(a, b)` stands for and(a, -b), and(-a, b), g = or(..) and
`g = ite(c, a, b)` for and(c, a), and(-c, b), g = or(..).

`pcnf(qcir, side)` gives the prenex CNF the proof talks about:
  side 'c' (false formula, clause proof): the prefix of the file with every gate variable
           existential, quantified right after the block of the innermost variable of its cone
           (in that block if it is existential, in the next one if it is universal), and the
           matrix: the Tseitin clauses of every gate (both directions) and the output unit.
           The formula is false iff the QCIR formula is false.
  side 't' (true formula, term proof): the same for the *dual* formula (quantifiers swapped,
           output negated), where a term of the QCIR formula is the negation of a clause.
           The dual is false iff the QCIR formula is true.
This is the placement with which miniQU (`--no-conedeps`) reduces; dependencies by cones
(`--conedeps`) allow more reductions than this prefix and are not supported.
"""
import gzip
import re

from .qbf import QBF


class QCIRError(Exception):
    pass


class QCIR:
    def __init__(self, path):
        self.n = 0
        self.names = {}
        self.qtype = {}      # quantified variable -> 'e'/'a' (free variables are 'e')
        self.block = {}      # quantified variable -> block index
        self.nblocks = 0
        self.gates = {}      # gate -> (kind 'and'/'or', [lits])
        self.depth = {}      # gate -> innermost block of its cone (-1: no variables)
        self.ngates = 0
        self.output = None
        self._parse(path)
        self.nvars = self.n + self.ngates

    def _parse(self, path):
        last_q = None
        out_text = None
        in_gates = False
        nb = -1
        opener = gzip.open if path.endswith('.gz') else open
        with opener(path, 'rt') as f:
            for ln, line in enumerate(f, 1):
                line = re.sub(r'\s', '', line)
                if not line or line.startswith('#'):
                    continue
                m = re.fullmatch(r'(exists|forall|free)\((.*)\)', line, re.I)
                if m:
                    if in_gates:
                        raise QCIRError(f"line {ln}: quantifier after gate")
                    q = 'a' if m.group(1).lower() == 'forall' else 'e'
                    for name in (m.group(2).split(',') if m.group(2) else []):
                        if name in self.names:
                            raise QCIRError(f"line {ln}: {name} defined twice")
                        self.n += 1
                        self.names[name] = self.n
                        self.qtype[self.n] = q
                        if q != last_q:
                            nb += 1
                            last_q = q
                        self.block[self.n] = nb
                    continue
                m = re.fullmatch(r'output\((.*)\)', line, re.I)
                if m:
                    out_text = m.group(1)
                    continue
                m = re.fullmatch(r'([^=()]+)=(and|or|xor|ite)\((.*)\)', line, re.I)
                if not m:
                    raise QCIRError(f"line {ln}: cannot parse {line!r}")
                in_gates = True
                name, kind = m.group(1), m.group(2).lower()
                lits = [self._lit(a, ln) for a in (m.group(3).split(',') if m.group(3) else [])]
                if name in self.names:
                    raise QCIRError(f"line {ln}: {name} defined twice")
                if kind in ('and', 'or'):
                    self._gate(kind, lits, name)
                elif kind == 'xor':
                    if len(lits) != 2:
                        raise QCIRError(f"line {ln}: xor needs 2 inputs")
                    a, b = lits
                    self._gate('or', [self._gate('and', [a, -b]), self._gate('and', [-a, b])], name)
                else:
                    if len(lits) != 3:
                        raise QCIRError(f"line {ln}: ite needs 3 inputs")
                    c, a, b = lits
                    self._gate('or', [self._gate('and', [c, a]), self._gate('and', [-c, b])], name)
        self.nblocks = nb + 1
        if out_text is None:
            raise QCIRError("no output statement")
        self.output = self._lit(out_text, 0)

    def _lit(self, text, ln):
        neg = text.startswith('-')
        name = text[1:] if neg else text
        if name not in self.names:
            raise QCIRError(f"line {ln}: {name!r} is not defined (yet)")
        v = self.names[name]
        return -v if neg else v

    def _gate(self, kind, lits, name=None):
        self.ngates += 1
        g = self.n + self.ngates
        if name is not None:
            self.names[name] = g
        self.gates[g] = (kind, lits)
        d = -1
        for l in lits:
            v = abs(l)
            d = max(d, self.block[v] if v <= self.n else self.depth[v])
        self.depth[g] = d
        return g

    def gate_clauses(self, g):
        kind, ins = self.gates[g]
        if kind == 'and':
            return [[-g, l] for l in ins] + [[g] + [-l for l in ins]]
        return [[g, -l] for l in ins] + [[-g] + list(ins)]


def pcnf(qc: QCIR, side='c'):
    """Prenex CNF (QBF object with variables numbered as in the proof) for one side."""
    flip = side == 't'
    q = {v: (('a' if t == 'e' else 'e') if flip else t) for v, t in qc.qtype.items()}
    btype = {}
    for v, b in qc.block.items():
        btype[b] = q[v]
    blocks = [[] for _ in range(qc.nblocks)]
    for v in range(1, qc.n + 1):
        blocks[qc.block[v]].append(v)
    lead, trail = [], []
    for g, d in qc.depth.items():
        if d < 0:
            if qc.nblocks and btype[0] == 'e':
                blocks[0].append(g)
            else:
                lead.append(g)
        elif btype[d] == 'e':
            blocks[d].append(g)
        elif d + 1 < qc.nblocks:
            blocks[d + 1].append(g)
        else:
            trail.append(g)
    bl = ([('e', lead)] if lead else []) + [(btype[b], vs) for b, vs in enumerate(blocks)] \
        + ([('e', trail)] if trail else [])
    clauses = []
    for g in qc.gates:
        for c in qc.gate_clauses(g):
            s = set(c)
            if not any(-l in s for l in s):
                clauses.append(sorted(s, key=abs))
    clauses.append([-qc.output if flip else qc.output])
    return QBF(qc.nvars, [b for b in bl if b[1]], clauses).finalize()


def write_cleansed(qc: QCIR, path):
    """Write the formula in cleansed QCIR (numeric identifiers, header with the largest id,
    only and/or gates), numbered as in QLRUP proofs: variables 1..n, gates n+1..n+m (xor and ite
    already expanded).  Free variables become an outermost existential block."""
    out = qc.output
    extra = abs(out) <= qc.n          # output is a variable: wrap it in a one-input gate
    top = qc.nvars + 1 if extra else qc.nvars
    with open(path, 'w') as f:
        f.write(f"#QCIR-G14 {top}\n")
        last, cur = None, []
        blocks = []
        for v in range(1, qc.n + 1):
            if qc.block[v] != last:
                if cur:
                    blocks.append((qc.qtype[cur[0]], cur))
                cur, last = [], qc.block[v]
            cur.append(v)
        if cur:
            blocks.append((qc.qtype[cur[0]], cur))
        for q, vs in blocks:
            f.write(f"{'exists' if q == 'e' else 'forall'}({', '.join(map(str, vs))})\n")
        f.write(f"output({top if extra else out})\n")
        for g in sorted(qc.gates):
            kind, ins = qc.gates[g]
            f.write(f"{g} = {kind}({', '.join(map(str, ins))})\n")
        if extra:
            f.write(f"{top} = and({out})\n")
