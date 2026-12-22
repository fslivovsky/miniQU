# Note for a new session: probing and equivalent literals

Task: add failed-literal probing and equivalent-literal detection (with
substitution) to the rewrite, as root-level rounds next to elimination and
vivification. Branch `rewrite/cadical-style`; start from its head.

## Why

On the SAT formula that refutes `JP-unsat-03-08-3` by expansion (6,580
circuit copies, 90 MB CNF) miniQU needs 762 s, 54,590 conflicts and 5.8e9
propagations; CaDiCaL 1.5.3 needs 180 s, 18,388 conflicts and 1.2e9.
Propagation speed is equal (about 7e6/s), and on random 3-SAT the two are
level. The gap is search effort on structured formulas. Expansion
(`src/expand.cpp`, on by default) produces exactly such formulas: copies of
the same circuit under different assignments, shared only when
syntactically equal.

Caveat, measured afterwards: that formula is a worst case, not what the
solver sees. miniQU itself (`--no-expanddual`, expansion on) refutes
`JP-unsat-03-08-3` in 73 s with 262,831 conflicts, 4,763 expansions and
only 17,841 copy variables (about four per expansion, through sharing and
constant folding), and elimination is active there: copies are gate
variables, 21,018 variables eliminated, 2,581 restored. Without
elimination it takes 90 s. So the flat CNF overstates the gap; measure
any new technique inside the solver on QCIR input, not on dumped CNF.

How to rebuild that test formula: run a CEGAR loop over the QCIR instance
with any SAT solver, adding one constant-folded copy of the circuit per
universal counterexample, and write the final CNF as QDIMACS with one
existential block. Note that elimination does nothing on it (every
variable is an input there); inside the solver the copies are gate
variables and are candidates.

## Read first

- `doc/rewrite/ARCHITECTURE.md` (10, 11.1) and `ROADMAP.md` for the
  conventions of root-level rounds.
- `src/elim.cpp` (header comment: schedule, level 0, learnt constraints,
  proof steps), `src/vivify.cpp` (probing-like propagation with decisions,
  saved phases, ticks budget), `src/simplify.cpp` (root units,
  `add_root_units`).
- `src/internal.cpp`, the search loop: where rounds are dispatched.
- `doc/proof-format.md`: every derived constraint needs a QLRUP step.
- CaDiCaL's `probe.cpp` and `decompose.cpp` for names and shape, as the
  other files follow CaDiCaL.

## What has to be right for QBF

1. Two sides. Clauses and cubes are separate constraint sets (`Kind`), and
   with QCIR input every gate has an existential variable for clauses and a
   universal one for cubes. Do each technique per kind, as `elim.cpp` and
   `vivify.cpp` do; an equivalence found in the clauses says nothing about
   the cubes.
2. Probing. Propagation includes universal reduction, so a conflict under
   a probe on an existential literal `l` yields the clause `(-l)` only
   through the usual analysis: derive the unit by conflict analysis (or
   check that the learnt clause reduces to the unit), not by assuming unit
   propagation is plain. Probe only primary literals of the kind
   (existential for clauses). Dually for cubes.
3. Equivalences. From binary clauses `(-a, b)` and `(-b, a)` over
   existential variables (SCCs of the binary implication graph).
   Substituting `b` by `a` is sound only if `a` may stand for `b` in every
   reduction: `a` must depend on no more than `b` does. With cone
   dependencies (`src/prefix.hpp`, `Cones`, including exclusion sets from
   expansion) pick as representative a variable whose dependency set is
   contained in that of every other member, and skip the class if there is
   none. A class that contains a literal and its negation is a root
   conflict of that kind. Universal literals are never substituted on the
   clause side.
4. Dependency learning (`--dl`, `src/depend.cpp`). Learnt dependencies
   refer to variables; after substitution the representative has to carry
   what the replaced variable had learnt, or dependencies have to be reset.
5. Proofs. A substituted clause is the original resolved with the binary
   clauses; emit it as a derived step with those premises and delete the
   original. Keep the binaries of a replaced variable in the proof until
   nothing refers to it. The certificate/model code (`model.cpp`,
   `certificate.cpp`) needs the value of a replaced variable.

## Interaction with existing code

- Expansion keeps tables by variable (`Expander::gate_of`, `table`,
  `input_copies`, `definition`, `creator`). A replaced variable must not
  be handed out again: either freeze variables the expander still refers
  to (`Flags::frozen`, used for input copies) or mark replaced variables
  like `eliminated` and extend `restore_gate`.
- Elimination: `ftab[v].eliminated`, occurrence lists, `elim_candidate`.
  Decide the order of rounds; CaDiCaL runs probe/decompose before elim.
- Decision variables: inputs are decision variables, gate variables are
  not. Replacing an input by another input changes the decision heaps.
- Units go through `simplifier.units` and `add_root_units`.
- Options are numeric (`src/options.hpp`); add `--probe`, `--decompose`
  with tick budgets, off by default until measured.

## Testing and measuring

- Build: release in a scratch build directory; also a sanitizer build.
  `ctest` has tests that need paths of another machine (baseline solver,
  the Lean checker) and a format check that already fails on untouched
  files; those failures are not yours.
- Fuzz verdicts against the same binary with the new options off:
  `tests/fuzz_expand.sh` shows the pattern (`tests/qcir_synth.py`,
  `tests/qcir_gen.py` families `reach:N`, `game:N`). Fuzz proofs with
  `tests/fuzz_expand_proof.sh` and `tests/qlrup_check.py`. With `--proof`
  expansion is off unless given, so proofs of the new rounds can be tested
  with and without `--expand`.
- Benchmarks: 376 QCIR instances, 900 s, 16 GB, 2 cores, seed 0, run by
  the separate "barkla" session on the cluster. Current reference on
  commit `4173934`: default (expansion on both sides) 266 solved, without
  expansion 224, cqesto 221. Ask for solved counts, PAR2, time and memory
  ratios on commonly solved instances, verdict disagreements and crashes.
- Report conflicts and propagations per solved instance as well as time:
  the aim is fewer conflicts, not faster propagation.

## Open at hand-over

- Proposed, not implemented: choose the expansion side by prefix (clause
  side for exists-first with one universal block, cube side for
  forall-first with one universal block, none with two or more universal
  blocks); 275 solved on existing data against 266.
- Expansion proofs use an extension step that only
  `tests/qlrup_check.py` reads; the Lean checker and `tools/qlrup-trim.cc`
  do not.

## Status (first implementation)

Built as `src/probe.cpp` (`--probe`) and `src/decompose.cpp`
(`--decompose`), both off by default; ARCHITECTURE 10.0 has the summary,
the head comments of the two files the arguments.

- Tested: unit tests `test/unit/probe.cpp`, `test/unit/decompose.cpp`;
  `tests/fuzz_probe.sh` (verdicts against the same binary with both off,
  sanitizer build, families synth0, reach, game, qcnf, synth under twelve
  option sets) and `tests/fuzz_probe_proof.sh` (proofs with
  `tests/qlrup_check.py`). No wrong verdict and no rejected proof. One
  timeout of the sanitizer build with `--probeint=1`: a probing round per
  conflict costs far more than the search on small instances.
- Measured only on generated instances (`tests/qcir_gen.py`), which says
  little. reach 120/60, three seeds, conflicts default / `--probe
  --probepre` / `--decompose` / both: 3718 / 869 / 507 / 509, 5268 / 5578
  / 5442 / 4535, 9117 / 8998 / 8206 / 9648; time within +-30% except the
  first (8.5 s to 5.4-5.9 s). The qcnf family is untouched (no binary
  structure, no units). No clear direction: the benchmark run decides.
- To ask of the cluster session: default against `--probe --probepre`,
  `--decompose`, and both, each with and without `--no-expand
  --no-expanddual`.
- Left out: mode 2, effort relative to search ticks, binary-first
  propagation.

## Status (extension stack)

`src/extend.cpp`: decision variables are replaced too
(`--decomposedecision`, on with `--decompose`), which makes decompose apply
to QDIMACS input. A replaced decision variable must occur in no constraint
of the other kind, so in QCIR input these are copies of inputs made by
expansion and the rare input that one encoding has lost; inputs that are
in both encodings stay (replacing one in the cubes too is no derivation).

- Tested: unit tests; `tests/fuzz_extend.sh` on QDIMACS with added
  equivalences (`tests/qdimacs_equiv.py`), verdicts against
  `--no-decompose` and certificates with `tests/check_cert.py`: 400
  formulas on the release build, 120 under each of seven option sets on
  the sanitizer build, no difference, no invalid certificate (a wrong sign
  in `extend_certificate` gives 5 invalid ones in 80). QCIR: 2040 verdict
  runs and 240 proofs, none wrong. On the generated QCIR families few
  decision variables are replaced (17 in 150 runs) and 2 were restored, so
  the restore path has little coverage beyond the unit tests.

## Status (benchmark r17, replacement by an outer literal)

Cluster run r17 on `cb87cd1` (376 QCIR instances, 900 s): default 266
solved, `--probe --probepre` 270 with about 10% fewer conflicts on
commonly solved instances, `--decompose` 265, both 266; without expansion
224 / 224 / 227 / 226. No crash or disagreement. The extension stack was
used in 93 runs, only on copies made by expansion.

After that run: `--decomposeouter` (on with `--decompose`) replaces a
variable by an equivalent literal of the other quantifier that it depends
on, as bloqqer does, and decides the formula when such an equivalence
cannot hold. Fixed with it: under `--dl` a replaced decision variable
could remain an unwatched dependency of another variable, which then
waited for it ("no eligible decision variable"); replacing a decision
variable now resets the dependencies. Fuzzed: QDIMACS with universal
equivalences (`tests/qdimacs_equiv.py`) 1200 release and 1120 sanitizer
runs, QCIR 2100 verdict runs, 320 proofs; nothing wrong. Not measured on
the benchmark set.

## Status (subsumption and strengthening)

`src/subsume.cpp`, `--subsume`, off by default; ARCHITECTURE 10.0 and the
head comment have the rules. Fuzzed with `--subsumeint=1`: QCIR 2400
verdict runs on the release build (1551 with a result of the round) and
200 on the sanitizer build, 360 proofs, QDIMACS 1200 runs with
certificates; nothing wrong. On generated instances the default schedule
finds almost nothing (the encodings have no subsumed constraints; one
round every 2000 conflicts); with `--subsumeint=200` it deletes and
shortens thousands of learnt constraints on reach 120/60 without fewer
conflicts and at 2-3 s more time. To ask of the cluster: default against
`--subsume` and `--subsume --subsumeint=200`.

The first version (`71f7ab9`) kept a "tried" bit in the constraint
header and so halved the largest constraint size: `2.1.qcir` then failed
with "constraint of 35139850 literals is too large" in every
configuration (found by the r18 run). The header is as before now; what
is new since the last complete round is recorded per variable and kind
(`Flags::subsume`), and a candidate is compared when at least two of its
variables are flagged. Fuzzed again: 1700 verdict runs, 180 proofs.

## Status (r18, defaults)

r18 (`71f7ab9` / `1e6eb38`, 376 QCIR, 900 s, seed 0): default 265,
`--subsume` 266, `--decompose` 269 (without `decomposeouter` 266),
`--probe --probepre --subsume` 271 (best PAR2), the same with
`--decompose` 272; without expansion 224, with `--subsume` 225 (12% fewer
conflicts and less time), with `--decompose` 229. `--subsumeint=200`
costs about 20% time for nothing. Subsumption is 1.9% of the CPU time, up
to 36% on single jctc and hadw instances with expansion. jctc8-pass timed
out with all three on at seed 0 and takes 1-3 s at seeds 1-3 (default: 91
s at seed 0, 1-9 s otherwise): the spread between the configurations is
within what one seed can produce.

Since then `probe`, `probepre` and `subsume` are on by default;
`decompose` stays off (one more instance at a worse PAR2, measured once).
Not measured: QDIMACS input, more than one seed.
