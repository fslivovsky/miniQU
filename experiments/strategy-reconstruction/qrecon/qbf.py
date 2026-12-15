"""QDIMACS formulas and quantifier prefixes."""
from dataclasses import dataclass, field


@dataclass
class QBF:
    nvars: int
    blocks: list            # [(quant 'e'/'a', [vars])], outermost first
    clauses: list           # list of lists of ints (as in the file, tautologies kept)
    qtype: dict = field(default_factory=dict)   # var -> 'e' / 'a'
    depth: dict = field(default_factory=dict)   # var -> block index
    pos: dict = field(default_factory=dict)     # var -> global position in the prefix

    def finalize(self):
        used = {abs(l) for c in self.clauses for l in c}
        quantified = {v for _, vs in self.blocks for v in vs}
        free = sorted(used - quantified)
        if free:  # free variables are existential and outermost
            if self.blocks and self.blocks[0][0] == 'e':
                self.blocks[0] = ('e', free + self.blocks[0][1])
            else:
                self.blocks.insert(0, ('e', free))
        p = 0
        for d, (q, vs) in enumerate(self.blocks):
            for v in vs:
                self.qtype[v] = q
                self.depth[v] = d
                self.pos[v] = p
                p += 1
        self.nvars = max([self.nvars] + list(self.pos.keys()))
        return self

    def is_univ(self, v):
        return self.qtype.get(abs(v)) == 'a'

    def universals(self):
        return [v for q, vs in self.blocks if q == 'a' for v in vs]

    def left_of(self, v, u):
        """True if variable v may legally occur in the condition of a rule for universal u.

        Existential v: its block is before u's block.  Universal v: v precedes u in the prefix
        (universals of one block are ordered by their position in the block)."""
        v = abs(v)
        if v not in self.pos:
            return False
        if self.qtype[v] == 'e':
            return self.depth[v] < self.depth[u]
        return self.pos[v] < self.pos[u]


def parse_qdimacs(path):
    blocks, clauses, nvars = [], [], 0
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t or t[0] == 'c':
                continue
            if t[0] == 'p':
                nvars = int(t[2])
                continue
            if t[0] in ('e', 'a'):
                vs = [int(x) for x in t[1:] if x != '0']
                if blocks and blocks[-1][0] == t[0]:
                    blocks[-1][1].extend(vs)
                else:
                    blocks.append((t[0], vs))
                continue
            clauses.append([int(x) for x in t if x != '0'])
    return QBF(nvars, blocks, clauses).finalize()


def write_qdimacs(path, blocks, clauses, nvars=None):
    if nvars is None:
        nvars = max([abs(l) for c in clauses for l in c] + [v for _, vs in blocks for v in vs] + [0])
    with open(path, 'w') as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for q, vs in blocks:
            if vs:
                f.write(f"{q} {' '.join(map(str, vs))} 0\n")
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
