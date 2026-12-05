# Possible optimizations

Candidates that have been identified but not implemented, with what is known
about each. Nothing here is scheduled. An entry should say where the idea
comes from, what it is expected to gain, what it touches, and what has been
measured; move it to `ARCHITECTURE.md` when it is implemented, or record here
why it was dropped.

## 1. Memory

Measured on `2.1.qcir` (QBF Gallery, hyperprop): 495 MB input, 17.6 million
gates, 35.1 million variables after encoding (two per gate), 52 million
original constraints with 121 million literals. The arena holds 211 million
words, under 1 GB, but the solver needs about 10 GB resident before the first
decision, and 12.5 GB with `--conedeps`. So more than nine tenths of the
footprint is not the constraints: it is per-variable bookkeeping and the
watch lists. Formulas of this size are rare in the benchmark set (`2.1`,
`2.2`, `5.2-3` are the ones above 8 GB), so these matter for robustness more
than for the solved count.

The comparison is with CaDiCaL and Kissat, from memory of their sources.

### 1.1 Watch lists in one shared array

*Done* (`watch.hpp`). All lists are slices of one pool, with offset, size
and capacity in a 12-byte header; a full list moves to the end with twice
its capacity, and the pool is packed at garbage collections when a quarter
of it is holes. The watches of the original constraints are built in one
pass when the search starts (`connect_watches`), and the application returns
freed allocator memory to the system after encoding (`release_free_memory`),
which matters once the tables are large blocks that cannot reuse it. On
`2.1`: peak 7.9 GB and 7.2 GB during search, from 9.1 and 8.8 GB; the search
is identical. Kissat's 8-byte header (free slots marked in place, no stored
capacity) was tried first and was 2% slower over 17 instances, up to 9%.


*Now.* `Watches` is a vector of `WatchList`, one per literal and kind; each
list is a 16-byte header and its own `realloc` block (`watch.hpp`). Gate
constraints are binary or ternary, so nearly every one of the tens of millions
of lists holds a handful of 8-byte watches, and the allocator's minimum block
and bookkeeping cost more than the watches do.

*Idea.* Kissat keeps all watch lists in one array and gives each list an
offset and a size; a list that grows moves to the end, and the array is
defragmented from time to time. No allocation per list.

*Expected.* Probably a few GB on `2.1`; not measured. Fewer allocator calls
while the formula is loaded.

*Touches.* `watch.hpp`, `propagate.cpp` (the loop holds pointers into a list
while it pushes to other lists, which may now move the storage), `collect.cpp`.
Propagation speed must be re-measured: the list header is read once per
propagated literal (ARCHITECTURE 6.1).

### 1.2 No watches during an elimination round

*Now.* A round builds the occurrence lists next to the watch lists
(`elim.cpp`: "the watches stay (no occurrence mode)"), and resolvents are
attached at once. Both structures are alive together.

*Idea.* As CaDiCaL does: free the watch lists at the start of a round, add
resolvents to the occurrence lists only, and attach everything at the end
with the root-level watch order that resolvents already use
(`order_root_watches`).

*Expected.* Room for the occurrence lists on large formulas (about 5 GB on
`2.1`, see 1.3). A moderate change.

*Touches.* `elim.cpp`, and whatever a round calls that propagates:
`add_root_units` runs after the round and needs the watches back first.

### 1.3 Compact occurrence lists

*Now.* `eliminator.occs` is a `std::vector<std::vector<Ref>>` with four
entries per variable (literal and kind): 24 bytes of header each, 3.4 GB on
`2.1` before a single reference is stored, plus one allocation per non-empty
list. Since `93f40a1` a round whose connection cost alone exceeds
`--elimticks` ends before allocating, so such formulas get no elimination.

*Idea.* Count, prefix-sum and fill one flat array of references (offset and
size per list), with the few lists that grow through resolvents kept
separately. Lists of the other kind are only tested for emptiness
(`try_eliminate`), so a count per literal would do for them.

*Expected.* About 1 GB of offsets and sizes plus 4 bytes per occurrence in
place of roughly 5 GB.

*Touches.* `elim.hpp`, `elim.cpp` (`connect_occs`, `flush_occs`, the
subsumption lookup, `add_resolvents`).

### 1.4 Elimination budget that scales

*Now.* `--elimticks` is a fixed 100 million literal visits per round; only
the interval between rounds grows. Connecting the lists visits every
literal, so a formula with more literals than that is never eliminated on.

*Idea.* CaDiCaL bounds the effort by a fraction of the propagations done so
far, between a minimum and a maximum. Alternatively do not charge the
connection against the budget, or scale the budget with the formula.

*Expected.* Elimination on large formulas at all. Needs 1.2 or 1.3 first,
or it brings the memory problem back.

### 1.5 Per-variable arrays

*Done in part.* The lists of dependency learning are created on first use
(`VarLists`: four bytes per variable instead of a vector, 3.0 GB less on
`2.1`, which has 2508 decision variables among 35 million); equal cone lists
are stored once (`Cones`: 2731 distinct lists among 15 million, about 2 GB
less); the front end announces the number of variables (`Solver::reserve`)
so that the tables are not grown by doubling (about 1 GB of slack). Peak
memory on `2.1` went from 12.5 GB to 9.1 GB with the search unchanged. Still
open: scores and phases for decision variables only, and the cones that
`Circuit::cones` builds for all gates while encoding.

*Before.* Every variable has, besides the flat arrays (`vals`, `vtab`, `scores`,
`phases`, `seen`, heap position): two `std::vector<Var>` for dependency
learning (`depend.on`, `depend.watching`, 48 bytes, almost all empty), a
`Dependencies` record for the cones (`Var` plus a vector, 32 bytes) and the
`VarInfo` of the prefix. Gate variables are never decided, so they need
neither a score, nor a phase, nor dependency lists. `--conedeps` costs
2.4 GB on `2.1`.

*Idea.* Dependency lists and scores for decision variables only (index by a
dense decision number); cone lists in one flat array with an offset per
variable; `Circuit::cones` freed, or computed gate by gate, during encoding.

*Expected.* Roughly 100 bytes per gate variable, 3 GB on `2.1`; not measured.

*Touches.* `depend.cpp`, `decide.cpp`, `heap.hpp`, `prefix.hpp`, `encode.cpp`.

### 1.6 Binary constraints only in the watch lists

*Tried in part, not adopted.* The cheap half is CaDiCaL's: flag the watch of
a two-literal constraint, whose blocker is then the other literal, and
decide it in propagation without loading the constraint (the literal order
that analysis expects is restored by two blind stores). Measured before:
binary constraints are 0 to 90% of the constraints propagation loads,
depending on the family (SR 90%, jctc 71%, chess 61%, klieber 0%). Measured
after, on ten instances with identical search: no instance faster, most 1 to
5% slower. The arenas of these benchmarks fit the cache, so the load that is
avoided was cheap, and the flag test is paid on every watch. The patch is
not in the repository.

The full version (no arena object at all) would save, on `2.1`, at least
35.5 million binary constraints of 12 bytes plus their 4-byte references:
about 0.6 GB of 7.2 GB. It needs a second representation of reasons and
conflicts in every analysis, and a place for the 64-bit proof id of each
binary constraint, which the arena object holds today.


*Idea.* Kissat allocates no clause for a binary clause: the watch is the
clause. Most gate constraints of an AND gate are binary.

*Expected.* The largest saving in the arena and in propagation time, but the
arena is the small part here (see above).

*Touches.* Propagation, analysis (reasons without a reference), reduction,
proof logging and the checker, for both kinds. Only after 1.1 and 1.2 have
been measured.

### 1.7 Variable compaction

*Idea.* CaDiCaL renumbers the active variables and shrinks the per-variable
arrays once enough of them are eliminated or fixed. On `2.1` root
simplification fixes 1.4 million of 35 million variables, so the gain there
is small; it would matter after a successful elimination.

## 2. Dependency learning

### 2.1 Keep dependencies that come back after a reset

*Background.* Forgetting all dependencies every fifth restart
(`--depreset=5`, the default) helps where the decision order gets locked
(bs128, hadw) and hurts on the game encodings: on chess four of five
conflicts after a reset are dependencies learnt again, and on connect about
half of the forgotten dependencies return and resets double the conflict
count. `--depresetmax=100` (the default) skips a reset where
relearning dominates; it fixes chess and does nothing for connect.

*Idea.* A dependency that was forgotten and learnt again survives the next
reset, but only when at least 40% of the forgotten dependencies came back.

*Measured* (prototype, 22 instances, 5 seeds, 60 s): 103 of 110 runs solved
with geometric mean 7.0 s, against 105 and 9.6 s for `--depresetmax=100`
alone and 101 and 10.3 s for the default. Chess 2 to 3 times faster,
connect-4x4 from about 30 s to about 11 s; SR-unsat-04-01-08-1 slower (40 s
against 20 to 30 s), bs128y solved on 2 of 5 seeds against 4. The instances
were chosen for being quick and the thresholds were tuned on them.

*Dropped variants.* Keeping without the 40% condition makes klieber 2 to 4
times slower and loses CM-sat-04-01-07-3; keeping for good times out on
hadw4-7, jctc10, JP and SR (77 of 110). Doubling the reset interval when
most dependencies return was worse than the fixed interval. Per-pair
lifetimes that double on relearning were worse than `--depreset=5` unless
capped so low that they changed nothing.

*Status.* Not in the repository. Needs a run on the full set.

## 3. Expansion

### 3.1 Lazy expansion of universal variables (`--expand`, prototype)

*Background.* On the circuit-minimisation families (`ex`, `router`, `i2c`:
a large existential block, then a small universal block) every learnt
clause is over the outer existential variables only, and reaching it means
resolving away each gate that depends on a universal variable, again for
every clause. An expansion-based solver adds a copy of the circuit for a
universal assignment once. Eager expansion of the universal block as
preprocessing (a script outside the solver) made eight of ten `ex`
instances easy for a SAT solver, the five without inner existential
variables with expansions of only 4 to 9 times the circuit.

*Done* (`expand.cpp`, off by default). A clause conflict above the root
happened under some universal assignment; if it is new, its copy of the
circuit is added at the root: an existential variable per new gate, defined
by clauses, that depends on no universal variable, and the unit clause of
the copied output. Gates independent of the universal variables are shared
with the original circuit, constants are folded and equal copies are one
variable. No new inference rule is needed: the unit follows by Q-resolution
from the definitions (see the head of `expand.cpp`). Restrictions: one
universal block with no existential input after it, mode 0 with cones, no
proof, no internal checker, and elimination is off while it is on.

*Measured* (local, 120 s): `ex57_7S510` true in 107 s, `ex61_6U38` false in
93 s, `router_size_202246_2U141` (60 universal variables) false in 96 s,
with 19 to 101 expansions; all three are timeouts at 900 s without the
option. `ex08`, `ex55`, `ex87` and one `i2c` instance were not solved in
120 s. After a few dozen expansions almost every conflict is among the
copies: the search is then SAT solving, and that is where the time goes
(more than a million conflicts for 30 expansions).

*Variants.* On the 117 instances of the benchmark set that have this form
(60 s, one seed, local) the default solves 56 and `--expand` 75, with none
lost: CM 1 to 6 of 7, DWs 0 to 4, hadw 11 to 15, SR 1 to 3, and klieber, CM,
SR and JP 16 to 50 times faster. A first partial version (only the
universal variables of the learnt clause before reduction; every earlier
copy and every asserted output copied again by each later expansion) solved
43: each expansion copied most of what the earlier ones had built, hundreds
of thousands of variables after 20 to 40 expansions. It was removed.
`--expandmode=1` (fan-in: instantiate the resolvent at the asserting
literal, copying only what its blocking gates are computed from) solved 57
of the 117, five the default does not and four fewer elsewhere, and is 6 to
64 times slower than full expansion where both solve: it states one
consequence per conflict and never gets the propagation of a full copy.

How often the universal literals of such a resolvent repeat (40 s, no
expansion): on `ex57` 2050 sets of about 3 of 11 universal variables cover
97% of 840,000 blocked clauses, on a `router` instance 7607 sets cover 65%;
on klieber, hadw and DWs nearly every set is unique. `--expandmode=2` uses
that: once a set has blocked `--expandfreq` clauses (10), the original
circuit is copied under it and the copied output asserted; the copy keeps
the other universal variables. On five `ex`, two `router` and one `i2c`
instance (120 s) it solved none, with thresholds 10 and 100, where full
expansion solves three: a partial copy folds fewer constants and shares
less, so 80 to 180 expansions use up the budget of ten times the variables,
against 20 to 170 full expansions with a tenth to a half of that.

*Tested.* `tests/fuzz_expand.sh`: 1000 synthesis-style instances
(`tests/qcir_synth.py`), three option sets, sanitizer build; the verdicts
agree with the solver without expansion, and about 80% of the runs expand.

*Open.* Elimination together with expansion (keep what later copies may
refer to). Proofs: a rule for introducing a defined gate. Existential
variables after the universal block (their copies are decision variables
that depend on no universal one, which the cones do not express yet), and
more than one universal block. When to expand: every new assignment is
right for these families and would be wrong where there are thousands of
universal variables. The SAT side of the solver: on the eagerly expanded
`ex` formulas CaDiCaL needs 5 to 30 times less time than miniQU.

### 3.2 Proofs of expansion by independent extension

Done for `--expandmode` 0, 2 and 3. One new proof step, `x v b nu`
(`doc/proof-format.md`, "Extension"): the new existential variable `v` is
the copy of the variable or gate `b` under the assignment `nu` of universal
variables, depends on what `b` depends on without the variables of `nu`, and
comes with the clauses `(not nu, -b, v)` and `(not nu, b, -v)`. Nothing else
is added to the proof system. The clauses that define a copy by its inputs
are resolvents of these with the clauses of the gate, and reduction removes
`not nu` because copies do not depend on it; the unit of the copied output
is derived the same way from the output clause. Copies of existential
inputs are the same step with an input as `b`, which ordinary extension by
definition could not express.

The solver's dependencies of a copy come from the inputs the copy still
has, and can be fewer than those of the gate without `nu`. The step then
also assigns, with any value, the open variables the gate depends on and
the copy does not. (Sound: the clauses of the definition are still derived,
and the relation between gate and copy under `nu` alone follows from them.)

Cost. The clauses relating a gate to its copy carry the literals of `nu`
the gate depends on, so the proof of one expansion has about (gates that
change) x (universal variables in their cones) literals. Measured on twelve
instances that full expansion solves in under 10 s: the search is the same
with and without a proof, the run takes 1.0 to 2.6 times as long, and the
binary proof has 1 MB to 680 MB (DW-unsat-09-23-1: 614 expansions, 5 s
without a proof, 13 s with). `tests/qlrup_check.py` verifies them (tried up
to 35 MB).

Open: the Lean checker and `qlrup-trim` do not read `x` steps; no proof
with `--expandmode=1` (the instantiated clause is a resolvent of the
analysis that has no id); proof size, for which the steps of an expansion
could be restricted to the gates below new copies.

