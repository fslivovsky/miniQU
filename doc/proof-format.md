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

### Extension

    x <var> <base> <lit> ... <lit> 0

introduces a new existential variable `<var>`: the copy of `<base>` under the
assignment that makes the literals true. `<var>` must not be a variable or
gate of the QCIR file or an earlier extension variable; `<base>` is an
existential variable of the file, a gate, or an earlier extension variable;
the literals are over universal variables of the file, at most one per
variable. miniQU writes these steps for the copies of gates and variables
that lazy expansion adds, always after an assignment step (see
"Instantiation" below, which also says what a copy is then). Without an
assignment step, as earlier versions of miniQU wrote them, the rest of this
section applies.

An extension variable occurs only in clauses. It depends on the universal
variables `<base>` depends on, except those of the literals. (For a chain of
copies: on the variables the gate or variable of the file at its end depends
on, except those of the literals of all steps on the way.)

Its clauses are given by original steps with `<var>` as the gate: for the
step `x v b l_1 ... l_k` the clauses are

    (-l_1, ..., -l_k, -b, v)   and   (-l_1, ..., -l_k, b, -v)

and, as for gates, an original clause is valid if it contains all literals of
one of them. There is no other rule for extension variables: the clauses that
define a copy by the copies of its inputs are derived by resolution from
these, and reduction then removes the literals `-l_i`, since no copy depends
on their variables.

Why this is sound: in the argument above, the value of `b` in a play is a
function of the values of the universal variables `b` depends on. Give `v`,
in every play, the value `b` has in the play in which the variables of
`l_1, ..., l_k` are changed so that the literals are true. In a play where
they are true already, that is the value of `b`, so both clauses hold; and
the value of `v` does not change when a variable of the literals changes, or
one that `b` does not depend on.

### Instantiation

    e <lit> ... <lit> 0

sets the current assignment: the one that makes the literals true. The
literals are over variables of the file, all universal or all existential,
one per variable, at least one. It stays the current assignment until the
next such step. With an assignment of universal variables the steps below
are about clauses and the copies are existential variables; with an
assignment of existential variables they are about terms and the copies are
universal variables that occur only in terms. miniQU writes these steps for
lazy expansion (`--expand`, and `--expanddual` for terms).

**Images.** Under the current assignment every variable and gate has an
image, a constant or a literal:

- an assigned variable: its value;
- another variable: the copy declared for it under a part of the current
  assignment (see below), if there is one, else itself;
- a gate none of whose inputs has another image than itself: itself;
- a gate with a copy declared under a part of the current assignment: that
  copy (if the copy is still the variable of its definition, see below);
- any other gate: take the images of its inputs; a false input of an `and`
  gate makes it false, true inputs are dropped, two complementary inputs
  make it false, no input left makes it true, one input left is the image;
  dually for `or`. Otherwise the kind of the gate and the set of the
  remaining literals are a *definition*, and the image is the extension
  variable with that definition. It is an error if there is none.

The image of a negative literal is the negated image.

**Copies.** After an assignment step,

    x <var> <base> <lit> ... <lit> 0

declares `<var>` as the copy of `<base>` under the listed literals, which
must be literals of the current assignment and include every assigned
variable that `<base>` depends on. `<base>` is a variable of the
file of the other quantifier than the assigned ones, or a gate. For a gate,
its inputs' images must leave a definition as above, which becomes the
definition of `<var>`; an extension variable declared later with the same
definition replaces it as the variable of that definition. No literal of the
definition may depend on a variable of the listed literals. `<var>` depends
on what `<base>` depends on except the variables of the literals, as for
the extension steps above, and it has the same two clauses (terms: the
negations of those clauses). In addition, original steps with `<var>` as
the gate may give the clauses of its definition, as for a gate of the file
(terms: their negations).

**Instances.**

    i <id> <c|t> <premise> <lit> ... <lit> 0

For a clause: take the literals that the current assignment makes false,
one per assigned variable, and the images of the literals of the premise.
It is an error if an image is true. False images are dropped. The result is
reduced, and all its literals must be among the literals of the step. For a
term: the literals the assignment makes true and the images; an error if an
image is false; true images are dropped.

Why this is sound: by induction over the circuit, in every play in which
the assignment holds each gate has the value of its image. For a declared
copy that is its two clauses; for a gate computed from its inputs it is
propositional; and a variable with a definition equals that definition in
every play, because it equals it where the assignment of its declaration
holds and neither side depends on the variables of that assignment. So the
clause before reduction follows from the premise and the definitions, and
reduction is the ordinary rule. Terms are the dual.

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
    x <var> <base> <lits> 0          is   'x' <var> <base> <lits> 0
    e <lits> 0                       is   'e' <lits> 0
    i <id> <c|t> <premise> <lits> 0  is   'i' <id> <type> <premise> <lits> 0

with `'o'`, `'a'`, `'d'`, `'x'`, `'e'`, `'i'` single bytes and `<type>` the number `0` for a clause
and `1` for a term.

## Tools

- `tests/qlrup_check.py FORMULA.qcir PROOF` is a simple reference checker.
- [qu-check](https://github.com/fslivovsky/qu-check) is a checker written and
  verified in Lean. It checks the steps of lazy expansion with an assignment
  (assignments, copies of gates and of variables, instances); a copy of a
  variable needs every variable of the other quantifier before it to be
  assigned, which is what miniQU writes. It does not read the literals of an
  extension step and rejects the two clauses of extension steps, which only
  earlier versions of miniQU wrote.
- `tools/qlrup-trim.cc` in the qu-check repository removes the steps that are not needed to derive the
  final empty constraint, and adds deletion steps after the last use of each
  constraint (`qlrup-trim [--binary|--text] [--renumber] [--formula FILE.qcir]
  INPUT OUTPUT`). Of the steps of lazy expansion it keeps all extension steps,
  and the assignments that an extension step or a needed instance refers to;
  with `--formula` it computes the images itself and keeps only the extension
  steps that a kept step mentions or used.

## Text format details

Steps are separated by newlines and tokens by spaces. Lines that are empty or
start with `#` are ignored.
