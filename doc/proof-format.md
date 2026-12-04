# QLRUP: the miniQU proof format

miniQU can write a proof of its result for QCIR input (`-proof=<file>`). The
proof lists the clauses and terms (cubes) the solver starts from and learns,
each learnt constraint together with the identifiers of the constraints it was
derived from, in the style of LRAT/LRUP. A proof that derives the empty clause
shows that the formula is false, and a proof that derives the empty term shows
that it is true.

Proofs are supported in modes 0 and 1 (Q-resolution and QU-resolution, with or
without dependency learning), but not in mode 2 (long-distance resolution).

## Variables

The proof refers to the variables and gates of the QCIR file by number:

- The quantified variables are numbered `1, ..., n` in the order in which they
  appear in the quantifier statements (`free`, `exists`, `forall`) of the file.
- The gates are numbered `n+1, n+2, ...` in the order of their definitions in
  the file. A gate `g = xor(a, b)` stands for three gates, in this order:
  `and(a, -b)`, `and(-a, b)`, and `g = or(...)` of the two. Likewise,
  `g = ite(c, a, b)` stands for `and(c, a)`, `and(-c, b)`, and `g = or(...)`
  of the two.

A literal is a nonzero integer `v` or `-v`. The number of a gate denotes the
variable representing the gate. A clause can only contain the existential
variable of a gate and a term only the universal one (see below), so the type
of the constraint determines which of the two is meant.

## Semantics

A proof is a sequence of steps that maintain a set of clauses and a set of
terms, each constraint with a positive identifier. Clauses and terms share one
space of identifiers, and an identifier cannot be given to a new constraint
while it is in use. Constraints are sets of literals and must not contain a
literal together with its negation.

In a clause the number of a gate stands for an existential variable that has
the value of the gate, and in a term for a universal one. The value of a gate
is a function of the quantified variables in its *cone*, the variables it
(transitively) depends on. That decides which variables a gate variable
depends on in a clause:

- an existential variable `y` of the QCIR file depends on every universal
  variable quantified before it;
- the variable of a gate `g` depends on every universal variable in the cone of
  `g`, and on every universal variable quantified before some existential
  variable in the cone of `g` (what the existential variables in the cone
  depend on).

For terms the same holds with the roles of existential and universal variables
exchanged: the variable of a gate depends on every existential variable in the
cone, and on every existential variable quantified before some universal
variable in the cone.

(A checker can compute this per gate from the innermost existential and the
innermost universal variable of the cone and the set of variables in the
cone. Placing the variable of each gate in the prefix right after the
innermost variable of its cone, and letting every variable depend on all
variables before it, gives more dependencies, never fewer; proofs that reduce
according to such a prefix, as earlier versions of this format required, are
therefore still valid.)

### Original constraints

    o <id> <c|t> <gate> <lit> ... <lit> 0

adds a clause (`c`) or term (`t`) that follows from the definition of a gate,
or from the output statement if `<gate>` is `0`.

Let `g` be a gate with inputs `l_1, ..., l_k`. The clauses of `g` are

| gate | clauses |
|---|---|
| `and` | `(-g, l_i)` for each `i`, and `(g, -l_1, ..., -l_k)` |
| `or`  | `(g, -l_i)` for each `i`, and `(-g, l_1, ..., l_k)` |

and the clause of the output statement `output(l)` is `(l)`. An original clause
is valid if it contains all literals of one of these clauses. An original term
is valid if the negations of its literals contain all literals of a clause of
the gate, or, for `<gate>` `0`, if it contains the output literal `l`. (For
example, the terms of `g = and(l_1, l_2)` are `(g, -l_1)`, `(g, -l_2)`, and
`(-g, l_1, l_2)`: no assignment that is consistent with the gate satisfies any
of them. The term `(l)` of the output is satisfied only if the formula is.)

### Derived constraints

    <id> <c|t> <lit> ... <lit> 0 <id_1> ... <id_m> 0

adds a clause or term `C` derived from the constraints `id_1, ..., id_m`, which
must be of the same type and `m >= 1`. For clauses, the derivation is checked
as follows (QU-resolution with universal reduction):

1. Let `R` be the clause `id_1`.
2. For `j = 2, ..., m`, let `A` be the clause `id_j`. If there is exactly one
   literal `p` in `A` such that `-p` is in `R`, replace `R` by the resolvent
   `(R \ {-p}) ∪ (A \ {p})`. If there is no such literal, `R` stays the same.
   If there are several, the step is invalid.
3. Apply reduction to `R` (see below). Every literal of the result must occur
   in `C`.

Reduction removes each universal literal `u` from `R` such that `-u` is not in
`R` and no existential variable in `R`, of the QCIR file or of a gate, depends
on the variable of `u` (see above). Note that the pivot of a resolution step
can be universal.

Why this is sound: fix a winning strategy for the existential variables of the
QCIR file, and give every gate variable the value of its gate. Every original
clause is then true in every play, and so is every resolvent of clauses that
are. If `R` is true in every play and `u` can be reduced, take any play and
change the value of the variable of `u` so that `u` is false: no other literal
of `R` changes its value (the existential variables in `R` and in the cones of
its gates are quantified before that variable, so the strategy answers as
before, and the variable is in none of those cones), so `R` without `u` is
true in the changed play and hence in the original one.

A step is also valid if this check succeeds when reduction is additionally
applied to `id_1` and to every resolvent in step 2. (This can make a
difference: a literal that can be reduced at some point may no longer be
reducible after further resolution steps. Checkers try the cheaper variant
first.)

Terms are checked in the same way with the roles of existential and universal
variables exchanged (so reduction removes existential literals).

A derived constraint without literals ends the proof: the empty clause means
that the formula is false, and the empty term means that it is true.

### Deletion

    d <id> ... <id> 0

removes constraints. Identifiers of removed constraints must not be used later.

## Binary format

A binary proof starts with the eight bytes `QLRUPb1\n`. It is followed by the
same steps, where each number is written as a variable-length unsigned integer
(seven bits per byte, least significant group first, the high bit set on all
but the last byte), a literal `l` is written as the number `2*|l| + (l < 0)`,
and

    o <id> <c|t> <gate> <lits> 0     is   'o' <id> <type> <gate> <lits> 0
    <id> <c|t> <lits> 0 <ids> 0      is   'a' <id> <type> <lits> 0 <ids> 0
    d <ids> 0                        is   'd' <ids> 0

with `'o'`, `'a'`, `'d'` single bytes and `<type>` the number `0` for a clause
and `1` for a term.

## Tools

- `tests/qlrup_check.py FORMULA.qcir PROOF` is a simple reference checker.
- [qu-check](https://github.com/fslivovsky/qu-check) is a checker written and
  verified in Lean.
- `tools/qlrup-trim.cc` removes the steps that are not needed to derive the
  final empty constraint, and adds deletion steps after the last use of each
  constraint (`qlrup-trim [--binary|--text] [--renumber] INPUT OUTPUT`).

## Text format details

Steps are separated by newlines and tokens by spaces. Lines that are empty or
start with `#` are ignored.
