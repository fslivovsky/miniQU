"""Decision-list strategies and Balabanov-Jiang extraction.

A strategy assigns to every universal variable u a decision list
    [(C_1, b_1), ..., (C_k, b_k)], default d
meaning: u := b_j for the first j such that every literal of clause C_j is false, else u := d.
(The condition of rule j is the negation of C_j.)

Balabanov-Jiang extraction (Balabanov & Jiang, FMSD 2012): traverse a Q-resolution refutation
in topological order; for every universal reduction  C v l  -->  C  removing a literal l on u,
append the rule (C, b) to u's list, where b is the value of u that falsifies l.  Earlier
reductions take precedence.  Two conventions are supported for steps that remove several
literals at once:

  * 'decomposed'   : the step is split into single-literal reductions, rightmost literal
                     first; the rule for u_i has condition  not(C v l_1 v ... v l_{i-1})
                     (it may mention universals preceding u_i in the prefix).
  * 'simultaneous' : every removed literal gets the condition not C (the original BJ rule).

Proofs produced by `proof.replay_trace` only contain single-literal reductions, for which the
two conventions coincide.
"""
from .qbf import QBF


class Strategy:
    def __init__(self, lists=None, default=None):
        self.lists = lists or {}       # u -> list of (frozenset C, b)
        self.default = default or {}   # u -> 0/1
        self.order = []                # global order: list of (u, rule index, step id)

    def nrules(self):
        return sum(len(r) for r in self.lists.values())

    def nliterals(self):
        return sum(len(C) for r in self.lists.values() for C, _ in r)

    def stats(self):
        return dict(dl_lists=len(self.lists), dl_rules=self.nrules(), dl_literals=self.nliterals())

    def check_dependencies(self, qbf: QBF):
        """Every rule of u only mentions variables preceding u. Returns an error string or None."""
        for u, rules in self.lists.items():
            if qbf.qtype.get(u) != 'a':
                return f"{u} is not a universal variable"
            for j, (C, b) in enumerate(rules):
                for l in C:
                    if not qbf.left_of(abs(l), u):
                        return f"rule {j} of {u} depends on {abs(l)}"
        return None

    def evaluate(self, u, assign):
        """Value of u under a (total on the relevant vars) assignment dict var->bool."""
        for C, b in self.lists.get(u, []):
            if all(assign[abs(l)] != (l > 0) for l in C):
                return b
        return self.default.get(u, 0)

    # -- I/O: decision lists grouped per universal (no global order) ----------------------
    def write(self, path):
        with open(path, 'w') as f:
            f.write(f"c decision lists: 'r u b lits 0' = if all lits false then u:=b\n")
            f.write(f"p dl {len(self.lists)} {self.nrules()}\n")
            for u in sorted(self.lists):
                f.write(f"d {u} {self.default.get(u, 0)}\n")
                for C, b in self.lists[u]:
                    f.write(f"r {u} {b} {' '.join(map(str, sorted(C, key=abs)))} 0\n")

    def write_order(self, path):
        with open(path, 'w') as f:
            for u, j, s in self.order:
                f.write(f"o {u} {j} {s}\n")


def read_strategy(path, order_path=None):
    st = Strategy()
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t or t[0] in ('c', 'p'):
                continue
            if t[0] == 'd':
                u = int(t[1])
                st.default[u] = int(t[2])
                st.lists.setdefault(u, [])
            elif t[0] == 'r':
                u, b = int(t[1]), int(t[2])
                C = frozenset(int(x) for x in t[3:] if x != '0')
                st.lists.setdefault(u, []).append((C, b))
    if order_path:
        with open(order_path) as f:
            for line in f:
                t = line.split()
                if t and t[0] == 'o':
                    st.order.append((int(t[1]), int(t[2]), int(t[3])))
    return st


def extract_bj(proof, convention='decomposed', default=0):
    """Balabanov-Jiang extraction from an explicit proof (steps in topological order)."""
    qbf = proof.qbf
    st = Strategy()
    for u in qbf.universals():
        st.lists[u] = []
        st.default[u] = default
    for s, A in enumerate(proof.ante):
        if len(A) != 1:
            continue
        before, after = proof.lits[A[0]], proof.lits[s]
        removed = sorted(before - after, key=lambda l: -qbf.pos[abs(l)])  # rightmost first
        if convention == 'decomposed':
            cur = set(before)
            for l in removed:
                cur.discard(l)
                u = abs(l)
                st.order.append((u, len(st.lists[u]), s))
                st.lists[u].append((frozenset(cur), 0 if l > 0 else 1))
        elif convention == 'simultaneous':
            for l in removed:
                u = abs(l)
                st.order.append((u, len(st.lists[u]), s))
                st.lists[u].append((after, 0 if l > 0 else 1))
        else:
            raise ValueError(convention)
    return st
