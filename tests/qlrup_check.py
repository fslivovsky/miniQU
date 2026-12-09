#!/usr/bin/env python3
"""Reference checker for QLRUP proofs of the miniQU QBF solver.

Usage: qlrup_check.py [--stats] FORMULA.qcir PROOF

FORMULA.qcir is the QCIR input (prenex; free/exists/forall, and/or/xor/ite
gates, output).  PROOF is a QLRUP proof in text format, or in binary format if
it starts with the 8 bytes "QLRUPb1\\n" (see doc/proof-format.md, which is the
specification implemented here).

Prints exactly one line on stdout:
  s VERIFIED TRUE          the proof derives the empty term
  s VERIFIED FALSE         the proof derives the empty clause
  s NOT VERIFIED: <reason> otherwise (reason names the line/step and the id)
Exit code 0 if verified, 1 otherwise.  The check stops at the first derived
constraint without literals.  With --stats, the number of original, derived
and deleted steps processed is printed to stderr.

The checker favours obvious correctness over speed.
"""
import re
import sys

MAGIC = b'QLRUPb1\n'


class Fail(Exception):
    pass


# --------------------------------------------------------------------------
# QCIR
# --------------------------------------------------------------------------

class Formula:
    """Variables 1..n are quantified, n+1..n+m are gates."""

    def __init__(self, path):
        self.n = 0
        self.nblocks = -1
        self.names = {}          # name -> variable number
        self.qtype = {}          # quantified var -> 'e' / 'a'
        self.block = {}          # quantified var -> block index
        self.depth = {}          # gate var -> depth (-1 if none)
        self.cone = {}           # gate var -> bit mask of the variables it depends on
        self.max_block = {}      # gate var -> {'e': b, 'a': b}: innermost block
                                 #   of an existential / universal variable
                                 #   in the cone (-1 if none)
        self.gates = {}          # gate var -> (kind 'and'/'or', [signed lits])
        self.num_gates = 0
        self.output = None       # signed literal
        self._parse(path)
        self.nvars = self.n + self.num_gates

    def _parse(self, path):
        last_q = None
        in_gates = False
        with open(path) as f:
            lines = f.read().split('\n')
        for ln, line in enumerate(lines, 1):
            line = re.sub(r'\s', '', line)
            if not line or line.startswith('#'):
                continue
            where = '%s line %d' % (path, ln)
            m = re.fullmatch(r'(exists|forall|free)\((.*)\)', line, re.I)
            if m:
                if in_gates:
                    raise Fail('%s: quantifier statement after gate definition' % where)
                kind = 'a' if m.group(1).lower() == 'forall' else 'e'
                args = m.group(2)
                for name in (args.split(',') if args else []):
                    if not name:
                        raise Fail('%s: empty variable name' % where)
                    if name in self.names:
                        raise Fail('%s: name %r defined twice' % (where, name))
                    self.n += 1
                    self.names[name] = self.n
                    self.qtype[self.n] = kind
                    if kind != last_q:
                        self.nblocks += 1
                        last_q = kind
                    self.block[self.n] = self.nblocks
                continue
            m = re.fullmatch(r'output\((.*)\)', line, re.I)
            if m:
                if self.output is not None:
                    raise Fail('%s: more than one output statement' % where)
                self.output = ('out', m.group(1), where)
                continue
            m = re.fullmatch(r'([^=()]+)=(and|or|xor|ite)\((.*)\)', line, re.I)
            if m:
                in_gates = True
                name, kind = m.group(1), m.group(2).lower()
                args = m.group(3)
                args = args.split(',') if args else []
                lits = [self._lit(a, where) for a in args]
                if name in self.names:
                    raise Fail('%s: name %r defined twice' % (where, name))
                if kind in ('and', 'or'):
                    self._new_gate(kind, lits, name)
                elif kind == 'xor':
                    if len(lits) != 2:
                        raise Fail('%s: xor needs exactly 2 inputs' % where)
                    a, b = lits
                    g1 = self._new_gate('and', [a, -b], None)
                    g2 = self._new_gate('and', [-a, b], None)
                    self._new_gate('or', [g1, g2], name)
                else:
                    if len(lits) != 3:
                        raise Fail('%s: ite needs exactly 3 inputs' % where)
                    c, a, b = lits
                    g1 = self._new_gate('and', [c, a], None)
                    g2 = self._new_gate('and', [-c, b], None)
                    self._new_gate('or', [g1, g2], name)
                continue
            raise Fail('%s: cannot parse %r' % (where, line))
        if self.output is None:
            raise Fail('%s: no output statement' % path)
        _, text, where = self.output
        self.output = self._lit(text, where)

    def _lit(self, text, where):
        neg = text.startswith('-')
        name = text[1:] if neg else text
        if name not in self.names:
            raise Fail('%s: %r is not defined (yet)' % (where, name))
        v = self.names[name]
        return -v if neg else v

    def _new_gate(self, kind, lits, name):
        self.num_gates += 1
        g = self.n + self.num_gates
        if name is not None:
            self.names[name] = g
        self.gates[g] = (kind, lits)
        d = -1
        cone = 0
        innermost = {'e': -1, 'a': -1}
        for l in lits:
            v = abs(l)
            d = max(d, self.block[v] if v <= self.n else self.depth[v])
            if v <= self.n:
                cone |= 1 << v
                q = self.qtype[v]
                innermost[q] = max(innermost[q], self.block[v])
            else:
                cone |= self.cone[v]
                for q in 'ea':
                    innermost[q] = max(innermost[q], self.max_block[v][q])
        self.depth[g] = d
        self.cone[g] = cone
        self.max_block[g] = innermost
        return g

    # -- prefix --------------------------------------------------------

    def rank(self, v):
        if v <= self.n:
            return 2 * self.block[v]
        return 2 * self.depth[v] + 1

    def before(self, a, b):
        return self.rank(a) < self.rank(b)

    def depends(self, b, v):
        """Whether variable or gate b depends on the quantified variable v of
        the other quantifier (doc/proof-format.md, "Reduction")."""
        if b <= self.n:
            return self.block[v] < self.block[b]
        if self.cone[b] >> v & 1:
            return True
        # v is left of a variable of the other quantifier in the cone
        other = 'a' if self.qtype[v] == 'e' else 'e'
        return self.block[v] < self.max_block[b][other]

    def orig_universal(self, v):
        return v <= self.n and self.qtype[v] == 'a'

    def orig_existential(self, v):
        return v <= self.n and self.qtype[v] == 'e'

    def gate_clauses(self, g):
        kind, ins = self.gates[g]
        if kind == 'and':
            return [{-g, l} for l in ins] + [{g} | {-l for l in ins}]
        return [{g, -l} for l in ins] + [{-g} | set(ins)]


# --------------------------------------------------------------------------
# Proof parsing: yields (location, step) with step one of
#   ('o', id, type, gate, lits)   ('a', id, type, lits, ants)   ('d', ids)
# --------------------------------------------------------------------------

def parse_text(path):
    with open(path, 'r') as f:
        data = f.read()
    for ln, line in enumerate(data.split('\n'), 1):
        s = line.strip()
        if not s or s.startswith('#'):
            continue
        where = 'line %d' % ln
        toks = s.split()
        try:
            yield where, _text_step(toks)
        except ValueError:
            raise Fail('%s: malformed line (non-integer token?)' % where)
        except Fail as e:
            raise Fail('%s: %s' % (where, e))


def _ints_to_zero(toks, pos):
    """Integers from toks[pos:] up to a 0; returns (list, next position)."""
    out = []
    while pos < len(toks):
        x = int(toks[pos])
        pos += 1
        if x == 0:
            return out, pos
        out.append(x)
    raise Fail('missing terminating 0')


def _ctype(tok):
    if tok == 'c':
        return 'c'
    if tok == 't':
        return 't'
    raise Fail('bad constraint type %r' % tok)


def _text_step(toks):
    if toks[0] == 'o':
        if len(toks) < 5:
            raise Fail('truncated original step')
        cid, t, gate = int(toks[1]), _ctype(toks[2]), int(toks[3])
        lits, pos = _ints_to_zero(toks, 4)
        if pos != len(toks):
            raise Fail('trailing tokens after final 0')
        return ('o', cid, t, gate, lits)
    if toks[0] == 'x':
        if len(toks) < 4:
            raise Fail('truncated extension step')
        v, base = int(toks[1]), int(toks[2])
        lits, pos = _ints_to_zero(toks, 3)
        if pos != len(toks):
            raise Fail('trailing tokens after final 0')
        return ('x', v, base, lits)
    if toks[0] == 'e':
        lits, pos = _ints_to_zero(toks, 1)
        if pos != len(toks):
            raise Fail('trailing tokens after final 0')
        return ('e', lits)
    if toks[0] == 'i':
        if len(toks) < 5:
            raise Fail('truncated instantiation step')
        cid, t, premise = int(toks[1]), _ctype(toks[2]), int(toks[3])
        lits, pos = _ints_to_zero(toks, 4)
        if pos != len(toks):
            raise Fail('trailing tokens after final 0')
        return ('i', cid, t, premise, lits)
    if toks[0] == 'd':
        ids, pos = _ints_to_zero(toks, 1)
        if pos != len(toks):
            raise Fail('trailing tokens after final 0')
        return ('d', ids)
    if len(toks) < 3:
        raise Fail('truncated step')
    cid, t = int(toks[0]), _ctype(toks[1])
    lits, pos = _ints_to_zero(toks, 2)
    ants, pos = _ints_to_zero(toks, pos)
    if pos != len(toks):
        raise Fail('trailing tokens after final 0')
    return ('a', cid, t, lits, ants)


class _Bin:
    def __init__(self, data):
        self.d = data
        self.p = len(MAGIC)

    def eof(self):
        return self.p >= len(self.d)

    def byte(self):
        if self.p >= len(self.d):
            raise Fail('unexpected end of file')
        b = self.d[self.p]
        self.p += 1
        return b

    def num(self):
        x, shift = 0, 0
        while True:
            b = self.byte()
            x |= (b & 0x7f) << shift
            shift += 7
            if not b & 0x80:
                return x

    def lit(self):
        x = self.num()
        if x == 0:
            return 0
        if x < 2:
            raise Fail('literal encoding %d denotes variable 0' % x)
        return -(x >> 1) if x & 1 else x >> 1

    def lits(self):
        out = []
        while True:
            l = self.lit()
            if l == 0:
                return out
            out.append(l)

    def nums(self):
        out = []
        while True:
            x = self.num()
            if x == 0:
                return out
            out.append(x)

    def ctype(self):
        t = self.num()
        if t == 0:
            return 'c'
        if t == 1:
            return 't'
        raise Fail('bad constraint type %d' % t)


def parse_binary(data):
    r = _Bin(data)
    k = 0
    while not r.eof():
        k += 1
        start = r.p
        where = 'step %d (byte offset %d)' % (k, start)
        try:
            tag = r.byte()
            if tag == ord('o'):
                cid = r.num()
                t = r.ctype()
                gate = r.num()
                yield where, ('o', cid, t, gate, r.lits())
            elif tag == ord('a'):
                cid = r.num()
                t = r.ctype()
                lits = r.lits()
                yield where, ('a', cid, t, lits, r.nums())
            elif tag == ord('d'):
                yield where, ('d', r.nums())
            elif tag == ord('x'):
                v = r.num()
                base = r.num()
                yield where, ('x', v, base, r.lits())
            elif tag == ord('e'):
                yield where, ('e', r.lits())
            elif tag == ord('i'):
                cid = r.num()
                t = r.ctype()
                premise = r.num()
                yield where, ('i', cid, t, premise, r.lits())
            else:
                raise Fail('unknown step tag byte %d' % tag)
        except Fail as e:
            raise Fail('%s: %s' % (where, e))


# --------------------------------------------------------------------------
# Checking
# --------------------------------------------------------------------------

class Checker:
    def __init__(self, formula):
        self.f = formula
        self.cons = {}           # id -> (type, frozenset of literals)
        self.stats = {'o': 0, 'a': 0, 'd': 0, 'x': 0, 'e': 0, 'i': 0}
        # Extension variables: v -> (base, literals of the assignment,
        # root, excluded).  v is the copy of 'base' under the assignment;
        # 'root' is the variable or gate of the formula at the end of the
        # chain of bases, and v depends on the universal variables root
        # depends on that are not in 'excluded' (the variables assigned
        # along the chain).
        self.ext = {}
        # Instantiation (doc/proof-format.md).  The current assignment
        # (variable -> value) and its type: 'c' if it assigns universal
        # variables (copies are existential and occur in clauses), 't' if
        # it assigns existential variables (copies are universal and occur
        # in terms).  Per extension variable its type; for a copy of a gate
        # declared under an assignment its definition (kind, literals); per
        # type the variable of each definition, and the copies of each base
        # by the variables and values of their part of the assignment; the
        # images of gates under the current assignment.
        self.alpha = None
        self.atype = None
        self.amask = 0
        self.exttype = {}
        self.extdef = {}
        self.deftab = {'c': {}, 't': {}}
        self.copies = {'c': {}, 't': {}}
        self.memo = {}

    def check_lits(self, lits, t='c'):
        for l in lits:
            if l == 0 or (abs(l) > self.f.nvars and
                          self.exttype.get(abs(l)) != t):
                raise Fail('literal %d is not a variable of the formula '
                           'or an extension variable of this type' % l)
            if -l in lits:
                raise Fail('complementary literals %d and %d' % (l, -l))
        return set(lits)

    def check_new_id(self, cid):
        if cid <= 0:
            raise Fail('identifier %d is not positive' % cid)
        if cid in self.cons:
            raise Fail('identifier %d is already in use' % cid)

    def original(self, cid, t, gate, lits):
        f = self.f
        self.check_new_id(cid)
        C = self.check_lits(lits, t)
        if gate in self.ext:
            what = 'clause' if t == 'c' else 'term'
            if t != self.exttype[gate]:
                raise Fail('id %d: extension variable %d has no %ss'
                           % (cid, gate, what))
            # A term is the negation of a clause, as for gates.
            S = C if t == 'c' else {-l for l in C}
            base, nu = self.ext[gate][:2]
            neg = {-l for l in nu}
            ok = neg | {-base, gate} <= S or neg | {base, -gate} <= S
            if not ok and gate in self.extdef:
                kind, ins = self.extdef[gate]
                if kind == 'and':
                    defs = ([{-gate, l} for l in ins] +
                            [{gate} | {-l for l in ins}])
                else:
                    defs = [{gate, -l} for l in ins] + [{-gate} | set(ins)]
                ok = any(cl <= S for cl in defs)
            if not ok:
                raise Fail('id %d: %s does not follow from extension '
                           'variable %d' % (cid, what, gate))
        elif gate == 0:
            if f.output not in C:
                raise Fail('id %d: %s does not contain the output literal %d'
                           % (cid, 'clause' if t == 'c' else 'term', f.output))
        else:
            if not f.n < gate <= f.nvars:
                raise Fail('id %d: gate %d is not a gate (gates are %d..%d)'
                           % (cid, gate, f.n + 1, f.nvars))
            S = C if t == 'c' else {-l for l in C}
            if not any(cl <= S for cl in f.gate_clauses(gate)):
                raise Fail('id %d: %s does not follow from gate %d'
                           % (cid, 'clause' if t == 'c' else 'term', gate))
        self.cons[cid] = (t, frozenset(C))

    def reduce(self, R, t):
        """Reduction of the set R (modified copy returned)."""
        f = self.f
        if t == 'c':
            removable, blocking = f.orig_universal, (lambda v: not f.orig_universal(v))
        else:
            removable, blocking = f.orig_existential, (lambda v: not f.orig_existential(v))
        bvars = [abs(l) for l in R if blocking(abs(l))]
        out = set(R)
        for u in R:
            v = abs(u)
            if removable(v) and -u not in R and not any(self.depends(b, v) for b in bvars):
                out.discard(u)
        return out

    def depends(self, b, v):
        if b in self.ext:
            root, excluded = self.ext[b][2:]
            return v not in excluded and self.f.depends(root, v)
        return self.f.depends(b, v)

    def assignment(self, lits):
        """e lits: the assignment that makes lits true, for the extension
        and instantiation steps that follow."""
        f = self.f
        if not lits:
            raise Fail('empty assignment')
        alpha = {}
        for l in lits:
            v = abs(l)
            if not 1 <= v <= f.n:
                raise Fail('assignment: %d is not a quantified variable' % v)
            if v in alpha:
                raise Fail('assignment: variable %d twice' % v)
            alpha[v] = l > 0
        types = {f.qtype[v] for v in alpha}
        if len(types) != 1:
            raise Fail('assignment of existential and universal variables')
        self.alpha = alpha
        self.atype = 'c' if types == {'a'} else 't'
        self.memo = {}
        # What can change: the assigned variables, and the variables of the
        # other quantifier right of one of them (they may have copies).
        first = min(f.block[v] for v in alpha)
        mask = 0
        for v in alpha:
            mask |= 1 << v
        q = 'e' if self.atype == 'c' else 'a'
        for v in range(1, f.n + 1):
            if f.qtype[v] == q and f.block[v] > first:
                mask |= 1 << v
        self.amask = mask

    def lookup(self, base):
        """The copy of base declared under a part of the current
        assignment, if it is still the variable of its definition."""
        t = self.atype
        for dom, table in self.copies[t].get(base, {}).items():
            try:
                key = tuple(self.alpha[u] for u in dom)
            except KeyError:
                continue
            v = table.get(key)
            if v is None:
                continue
            d = self.extdef.get(v)
            if d is None or self.deftab[t].get(d) == v:
                return v
        return None

    def image_var(self, v):
        """The image of the variable or gate v under the current
        assignment: True, False or a literal."""
        f = self.f
        if v > f.nvars:
            return v
        if v <= f.n:
            if v in self.alpha:
                return self.alpha[v]
            if self.amask >> v & 1:
                c = self.lookup(v)
                if c is not None:
                    return c
            return v
        if not f.cone[v] & self.amask:
            return v
        if v in self.memo:
            return self.memo[v]
        stack = [v]
        while stack:
            g = stack[-1]
            if g in self.memo:
                stack.pop()
                continue
            pending = [abs(l) for l in f.gates[g][1]
                       if f.n < abs(l) and f.cone[abs(l)] & self.amask
                       and abs(l) not in self.memo]
            if pending:
                stack.extend(pending)
                continue
            stack.pop()
            c = self.lookup(g)
            if c is None:
                c = self.fold(g)
                if isinstance(c, tuple):
                    d = c
                    c = self.deftab[self.atype].get(d)
                    if c is None:
                        raise Fail('no copy of gate %d under the assignment '
                                   'has been declared' % g)
            self.memo[g] = c
        return self.memo[v]

    def image(self, l):
        c = self.image_var(abs(l))
        if c is True or c is False:
            return c if l > 0 else not c
        return c if l > 0 else -c

    def fold(self, g):
        """The gate g under the current assignment: True, False, a literal
        (the gate itself if no input changes), or a definition: (kind,
        frozenset of literals)."""
        kind, ins = self.f.gates[g]
        absorbing = kind == 'or'
        lits = set()
        changed = False
        for l in ins:
            c = self.image(l)
            if c is True or c is False:
                if c is absorbing:
                    return absorbing
                changed = True
                continue
            if c != l:
                changed = True
            lits.add(c)
        if not changed:
            return g
        if any(-l in lits for l in lits):
            return absorbing
        if not lits:
            return not absorbing
        if len(lits) == 1:
            return next(iter(lits))
        return (kind, frozenset(lits))

    def instance(self, cid, t, premise, lits):
        """i id t premise lits: the constraint premise under the current
        assignment, reduced."""
        self.check_new_id(cid)
        C = self.check_lits(lits, t)
        if self.alpha is None or self.atype != t:
            raise Fail('id %d: no assignment for this type' % cid)
        if premise not in self.cons:
            raise Fail('id %d: premise %d does not exist (or was deleted)'
                       % (cid, premise))
        if self.cons[premise][0] != t:
            raise Fail('id %d: premise %d has a different type'
                       % (cid, premise))
        # Clause: the literals the assignment makes false, and the images
        # of the literals of the premise.  Term: dually.
        vanishing = t == 'c'
        if t == 'c':
            R = {-v if val else v for v, val in self.alpha.items()}
        else:
            R = {v if val else -v for v, val in self.alpha.items()}
        for l in self.cons[premise][1]:
            c = self.image(l)
            if c is True or c is False:
                if c is vanishing:
                    raise Fail('id %d: the assignment %s premise %d'
                               % (cid, 'satisfies' if t == 'c'
                                  else 'falsifies', premise))
                continue
            if -c in R:
                raise Fail('id %d: the instance of premise %d is trivial'
                           % (cid, premise))
            R.add(c)
        missing = sorted(self.reduce(R, t) - C)
        if missing:
            raise Fail('id %d: literals %s%s of the instance are not in '
                       'the stated constraint'
                       % (cid, missing[:8], ' ...' if len(missing) > 8 else ''))
        self.cons[cid] = (t, frozenset(C))

    def declared(self, v, base, lits):
        """x v base lits after an assignment: v is the copy of base under
        the part lits of the current assignment."""
        f = self.f
        t = self.atype
        if v <= f.nvars or v in self.ext:
            raise Fail('extension variable %d is already a variable' % v)
        nu = {}
        for l in lits:
            u = abs(l)
            if self.alpha.get(u) is not (l > 0) or u in nu:
                raise Fail('extension variable %d: %d is not a literal of '
                           'the assignment' % (v, l))
            nu[u] = l > 0
        primary = f.orig_existential if t == 'c' else f.orig_universal
        secondary = f.orig_universal if t == 'c' else f.orig_existential
        # The literals must cover every assigned variable base depends on:
        # the copy is taken under the whole assignment.
        if 1 <= base <= f.nvars:
            for u in self.alpha:
                if u not in nu and f.depends(base, u):
                    raise Fail('extension variable %d: base %d depends on '
                               'the assigned variable %d, which is not '
                               'listed' % (v, base, u))
        if 1 <= base <= f.n and primary(base):
            pass
        elif f.n < base <= f.nvars:
            d = self.fold(base)
            if not isinstance(d, tuple):
                raise Fail('extension variable %d: gate %d under the '
                           'assignment is not a gate of several inputs'
                           % (v, base))
            # No input of the copy may depend on a variable the copy is
            # said not to depend on.
            for l in d[1]:
                b = abs(l)
                if secondary(b):
                    continue
                for u in nu:
                    if self.depends(b, u):
                        raise Fail('extension variable %d: its input %d '
                                   'depends on variable %d' % (v, l, u))
            self.extdef[v] = d
            self.deftab[t][d] = v
            self.memo[base] = v
        else:
            raise Fail('extension variable %d: base %d is not a gate or a '
                       'variable of the right quantifier' % (v, base))
        dom = tuple(sorted(nu))
        self.copies[t].setdefault(base, {}).setdefault(dom, {})[
            tuple(nu[u] for u in dom)] = v
        self.ext[v] = (base, frozenset(lits), base, frozenset(nu))
        self.exttype[v] = t

    def extension(self, v, base, lits):
        if self.alpha is not None:
            return self.declared(v, base, lits)
        self.plain_extension(v, base, lits)
        self.exttype[v] = 'c'

    def plain_extension(self, v, base, lits):
        """x v base lits: the new existential variable v is the copy of the
        existential variable or gate base under the assignment that makes
        the universal literals lits true."""
        f = self.f
        if v <= f.nvars or v in self.ext:
            raise Fail('extension variable %d is already a variable' % v)
        if base in self.ext:
            root, excluded = self.ext[base][2:]
        elif 1 <= base <= f.nvars and not f.orig_universal(base):
            root, excluded = base, frozenset()
        else:
            raise Fail('extension variable %d: base %d is not an existential '
                       'variable or a gate' % (v, base))
        for l in lits:
            if not f.orig_universal(abs(l)):
                raise Fail('extension variable %d: %d is not a universal '
                           'variable' % (v, abs(l)))
            if -l in lits:
                raise Fail('extension variable %d: complementary literals '
                           '%d and %d' % (v, l, -l))
        self.ext[v] = (base, frozenset(lits), root,
                       excluded | {abs(l) for l in lits})

    def derived(self, cid, t, lits, ants):
        self.check_new_id(cid)
        C = self.check_lits(lits, t)
        if not ants:
            raise Fail('id %d: no antecedents' % cid)
        for a in ants:
            if a not in self.cons:
                raise Fail('id %d: antecedent %d does not exist (or was deleted)'
                           % (cid, a))
            if self.cons[a][0] != t:
                raise Fail('id %d: antecedent %d has a different type' % (cid, a))
        # Reducing only at the end is cheaper and is tried first; reducing after
        # every step can succeed where that fails.
        try:
            R = self.chain(cid, t, ants, eager=False)
            if R - C:
                raise Fail('retry')
        except Fail:
            R = self.chain(cid, t, ants, eager=True)
        missing = sorted(R - C)
        if missing:
            raise Fail('id %d: derived literals %s are not in the stated '
                       'constraint' % (cid, missing))
        self.cons[cid] = (t, frozenset(C))

    def chain(self, cid, t, ants, eager):
        """The result of resolving the antecedents in order, reduced."""
        R = set(self.cons[ants[0]][1])
        if eager:
            R = self.reduce(R, t)
        for a in ants[1:]:
            A = self.cons[a][1]
            clash = [p for p in A if -p in R]
            if len(clash) > 1:
                raise Fail('id %d: antecedent %d clashes on several literals %s'
                           % (cid, a, sorted(clash)))
            if clash:
                p = clash[0]
                R = (R - {-p}) | (set(A) - {p})
                if eager:
                    R = self.reduce(R, t)
        return self.reduce(R, t)

    def delete(self, ids):
        for i in ids:
            if i not in self.cons:
                raise Fail('deleting unknown identifier %d' % i)
            del self.cons[i]

    def run(self, steps):
        for where, step in steps:
            try:
                if step[0] == 'o':
                    self.stats['o'] += 1
                    self.original(*step[1:])
                elif step[0] == 'a':
                    self.stats['a'] += 1
                    self.derived(*step[1:])
                    if not step[3]:
                        return 'TRUE' if step[2] == 't' else 'FALSE'
                elif step[0] == 'x':
                    self.stats['x'] += 1
                    self.extension(*step[1:])
                elif step[0] == 'e':
                    self.stats['e'] += 1
                    self.assignment(step[1])
                elif step[0] == 'i':
                    self.stats['i'] += 1
                    self.instance(*step[1:])
                    if not step[4]:
                        return 'TRUE' if step[2] == 't' else 'FALSE'
                else:
                    self.stats['d'] += 1
                    self.delete(step[1])
            except Fail as e:
                raise Fail('%s: %s' % (where, e))
        raise Fail('proof ends without deriving an empty clause or term')


def main(argv):
    args = argv[1:]
    stats = False
    if args and args[0] == '--stats':
        stats = True
        args = args[1:]
    if len(args) != 2:
        sys.stderr.write(__doc__)
        return 2
    chk = None
    try:
        chk = Checker(Formula(args[0]))
        try:
            with open(args[1], 'rb') as f:
                head = f.read(len(MAGIC))
                if head == MAGIC:
                    steps = parse_binary(head + f.read())
                else:
                    steps = parse_text(args[1])
        except OSError as e:
            raise Fail('cannot read proof: %s' % e)
        verdict = chk.run(steps)
    except Fail as e:
        print('s NOT VERIFIED: %s' % e)
        code = 1
    else:
        print('s VERIFIED %s' % verdict)
        code = 0
    if stats and chk is not None:
        sys.stderr.write('original %d derived %d deleted %d extension %d\n'
                         % (chk.stats['o'], chk.stats['a'], chk.stats['d'],
                            chk.stats['x']))
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv))
