# miniQU

miniQU is a QCDCL solver for quantified Boolean formulas (QBF), written in C++20 in the style of
[CaDiCaL](https://github.com/arminbiere/cadical) and descended from the MiniSat-based solver it
started as. It reads prenex formulas in QDIMACS (CNF matrix) or QCIR (circuit matrix) format,
learns clauses and terms (cubes), and supports dependency learning as well as propagation and
learning with QU-resolution and long-distance Q-resolution. Constraints live in an arena and
watch lists are kept in memory in the order of their accesses, as in MiniSat. The structure of
the sources is described in `doc/rewrite/ARCHITECTURE.md`; where the previous implementation lives
is said at the end of "Building".

Candidate optimizations that are not implemented (memory footprint, dependency learning) are
collected in `doc/rewrite/OPTIMIZATIONS.md`. State of the rewrite: `doc/rewrite/REPORT.md` (what was built and how it was verified) and
`doc/rewrite/HANDOFF.md` (set-up on a fresh machine, postponed tests, benchmark plan, open
decisions). Bounded variable elimination (`--elim`) and vivification (`--vivify`) are initial
versions, off by default and not benchmarked.

## Building

A C++20 compiler (GCC 11 or clang 15), CMake 3.22 and zlib are required; the tests also need
Python 3 (standard library), `clang-format`, `taskset` and `prlimit`. The presets of
`CMakePresets.json` put the build trees next to the repository, in `../miniqu-work/build/<preset>`:

| preset | use |
|---|---|
| `release` | benchmarks: `-O3`, no assertions, no logging code, LTO |
| `release-clang` | the same with clang++ |
| `debug` | development: `-O0`, assertions, logging code (`--log=1`) |
| `asan` | fuzzing: address and undefined behaviour sanitizers, assertions |
| `log` | tracing a long run: optimised, logging code, no assertions |

```bash
cmake --preset release
cmake --build --preset release -j8     # ../miniqu-work/build/release/miniQU
ctest --preset release                 # unit tests, formatting, encoding, tooling, regressions, fuzzing
```

`ctest` (46 tests) needs the Lean proof checker (`qlrup-check`) and the frozen baseline binary for
the end-to-end tests; how to get both, and the absolute paths the test scripts expect, is in
`doc/rewrite/HANDOFF.md`, section 1. Without CMake presets, `cmake -S . -B build
-DCMAKE_BUILD_TYPE=Release` builds the same targets: `miniQU`, `qlrup-trim` (proof trimmer) and the
unit tests.

The previous implementation (commit c39005a, MiniSat layout) is no longer in the tree: its sources are
`git show c39005a:minisat/core/Solver.cc` and the worktree `/home/ec2-user/miniqu-work/baseline-src`, and
its frozen binary, the reference of the benchmarks, is `/home/ec2-user/miniqu-work/baseline/miniQU`.

## Usage

```bash
miniQU [options] <input-file> [result-file]
```

The input is parsed as QCIR if the file name ends in `qcir` (or if `--qcir` is given), and as
(optionally gzipped) QDIMACS otherwise; without a file QDIMACS is read from standard input. The
result is printed as `SATISFIABLE` or `UNSATISFIABLE`, and the exit code is 10 for true and 20 for
false formulas.

Options are written `--name=value`, `--name` (value 1) and `--no-name` (value 0). A single dash and
hyphens inside names are accepted as well, so the spellings of the previous solver keep working
(`-ccmin-mode=3`, `-early-tseitin`, `-no-dl`, `-cpu-lim=60`, `-proof-binary`). `--help` lists every
option with its default and range.

The defaults are the best configuration measured (`--dl --conedeps --ccminmode=3 --elim --vivify
--depreset=5 --depresetmax=100`); proofs can be written for it. At 900 s on the 376 QCIR instances
of the QBF Gallery set it solved 222.0 instances on average over four seeds (221.5 with
`--depresetmax=0`, at 1.12 times the run time; 215.0 with `--depreset=20` as well). The plain
solver is `--no-dl --no-conedeps --ccminmode=0 --no-elim --no-vivify`. The most important
options:

| Option | Default | Description |
|---|---|---|
| `--dl` | on | Dependency learning: decisions may be made in any order, and dependencies between variables are learnt from conflicts. |
| `--mode=<0,1,2>` | 0 | Propagation and learning with Q-resolution (0), QU-resolution (1), or long-distance Q-resolution (2). |
| `--ccminmode=<0..3>` | 3 | Minimization of learnt clauses and terms: none (0), local (1) and recursive (2) minimization, or recursive minimization that takes reduction into account (3). Proofs and traces cover minimization (chain extension, `doc/proof-format.md`). |
| `--earlytseitin` / `--no-earlytseitin` | on | QCIR only: quantify the variables that represent gates right after the innermost variable the gate depends on (see below). |
| `--legacyanalyze` | off | Use the analysis of the previous solver (`analyze_qu`) in mode 0. |
| `--conedeps` | on | QCIR only: a gate variable depends only on the variables its gate depends on, so more literals can be reduced (see "Dependencies by cones" below). Applies in mode 0 without `--legacyanalyze`, `--trace` and `--cert`, and is switched off otherwise (asking for it explicitly together with one of these is an error). `--conelimit=<n>` (64) bounds the set of variables stored per gate. |
| `--elim` | on | Bounded variable elimination before the search and in inprocessing rounds (QCIR input, modes 0 and 1): existential gate variables by clause resolution, universal ones by cube resolution; a variable is eliminated only if it is rightmost in every constraint of its kind and occurs in no constraint of the other kind. Sub-options `--elimclause`, `--elimcube`, `--elimpre`, `--eliminp`, `--elimint`, `--elimbound`, `--elimboundmax`, `--elimsubsume`, `--elimocclim`, `--elimclslim`, `--elimticks`. |
| `--vivify` | on | Vivification of learnt clauses and cubes in inprocessing rounds (modes 0 and 1). Sub-options `--vivifyclause`, `--vivifycube`, `--vivifyint`, `--vivifyticks`, `--vivifyonce`, `--vivifytier`. |
| `--probe` | off | Failed literal probing with hyper binary resolution in inprocessing rounds (modes 0 and 1), on clauses and on cubes. Not yet measured on the benchmark set. Sub-options `--probeclause`, `--probecube`, `--probepre`, `--probeint`, `--probeticks`, `--probehbr`. |
| `--decompose` | off | Equivalent literal substitution (modes 0 and 1): variables in a strongly connected component of the binary implication graph are replaced by a representative they may depend on. Not yet measured on the benchmark set. With `--decomposedecision` (on) decision variables are replaced too, which extends it to QDIMACS input; their values in the certificate come from an extension stack. With `--decomposeouter` (on) a variable equal to a literal of the other quantifier that it depends on is replaced by it. Sub-options `--decomposeclause`, `--decomposecube`, `--decomposedecision`, `--decomposeouter`, `--decomposepre`, `--decomposeint`. |
| `--subsume` | off | Subsumption and strengthening by self-subsuming resolution in inprocessing rounds (modes 0 and 1), on clauses and on cubes, irredundant and learnt. Not yet measured on the benchmark set. Sub-options `--subsumeclause`, `--subsumecube`, `--subsumepre`, `--subsumeint`, `--subsumeticks`, `--subsumeocclim`, `--subsumesize`. |
| `--rootsimp`, `--tiers`, `--glueupdate`, `--reusetrail` | on | Root-level simplification, tiers of learnt constraints by glue (`--tier1glue=2`, `--tier2glue=6`, reductions every `--reduceint=300` conflicts, growing), glue update in analysis, trail reuse at restarts. |
| `--depreset=<n>`, `--depresetmax=<p>` | 5, 100 | With `--dl`: forget the learnt dependencies every n-th restart. A due reset is skipped while the dependencies learnt since the last one exceed p percent of the learnt constraints, which is where learning them again dominates the search (the chess instances, about 2.5 times faster with it); `--depresetmax=0` never skips. |
| `--expand` | on | Lazy expansion of universal variables for QCIR input (any prefix; existential inputs right of an instantiated universal variable are copied too) (`doc/rewrite/OPTIMIZATIONS.md`, 3.1). Copies of the circuit under the universal assignments met at clause conflicts are added as new gates. Mode 0 with `--conedeps`. With `--proof` or `--check` it is off unless given explicitly: its proofs have extension steps (`doc/proof-format.md`) that so far only `tests/qlrup_check.py` checks, and there are none with `--expandmode=1`. `--expandmode` (0 to 5), `--expandint`, `--expandmax`, `--expandkeep`, `--expanddecide`, `--expandphase`. |
| `--expanddual` | on | The same on the cube side. At a cube conflict the negated circuit is copied under the values of the existential variables; the copies are universal variables defined by cubes. Independent of `--expand`; always as `--expandmode=0`. No proofs: off with `--proof` or `--check` unless given explicitly, and then an error with `--proof`. |
| `--restartmode=<0,1>` | 0 | Luby (or geometric) restarts (0), or restarts by glue averages per kind (1). |
| `--cert` | off | Print the assignment of the decision variables of the outermost block (`V` line). Not reliable with `--mode=1` (`doc/rewrite/REPORT.md`, section 6). |
| `--proof=<file>` | | Write a proof in the QLRUP format (QCIR input, modes 0 and 1); see `doc/proof-format.md`. |
| `--proofbinary` | off | Write the proof in the binary format. |
| `--trace=<file>` | | Write a trace in the older format (modes 0 and 1). |
| `--cpulim=<s>`, `--memlim=<MB>` | none | Resource limits. |
| `--seed=<n>` | 0 | Randomise the initial variable scores (0 = deterministic). |
| `--verb=<0..3>` | 1 | Verbosity; `--verb=1` also prints the `c stat` counters. |

The remaining options (restart, reduction, tier and stress parameters, `--check`, `--log`,
`--profile`) are described by `--help` and in `doc/rewrite/ARCHITECTURE.md` (9.1, and 10.0 for
elimination and vivification). Both new techniques write complete proofs; in mode 2, and for
elimination on QDIMACS input, they are not applied (a notice is printed at `--verb=1`).

Whether dependency learning pays off depends on the instance: it can be
essential when following the quantifier prefix forces bad decisions, and it
can be slower on formulas with many alternations where the prefix order is a
good guide. Neither setting is recommended here; the benchmark results in
`bench/results/` compare both.

### QCIR support

Prenex QCIR-G14 with `and`, `or`, `xor`, and `ite` gates is supported. Free
variables are treated as outermost existential variables. Malformed or
unsupported input (such as quantifiers inside the matrix) is reported as an
error.

A circuit is encoded twice, with separate variables for the gates: once as
clauses (with existential gate variables) and once as terms (with universal
gate variables), both using the Plaisted-Greenbaum encoding. Gate variables
are never used as decision variables.

## Implementation notes

### Conflict analysis

In mode 0, clauses and terms are learnt by `analyze_q` (`src/analyze.cpp`). Since
propagation ignores the quantifier prefix, every literal of a conflicting
constraint and of the reasons on the trail is assigned, and conflict analysis
is essentially first-UIP learning with one extra condition. Call the
variables that can be resolved on *primary* (existential variables for
clauses, universal variables for terms) and the others *secondary*. A
secondary literal that would be unassigned after backtracking cannot stay in
the learnt constraint, so it must be removed by universal/existential
reduction, which in turn requires that all primary literals to its right are
resolved away first. The analysis is a single pass over the trail:

1. Resolve away primary literals in reverse assignment order until reaching
   one that is the only primary literal on its decision level, and that is to
   the left of all secondary literals assigned on that level or later (the
   *blocked* literals).
2. Keep resolving away the primary literals to the right of the leftmost
   blocked literal.

If a literal that has to be resolved away is a decision, the decision was made
out of order: instead of a constraint, the solver learns that the variable
depends on the leftmost blocked variable. Without dependency learning,
decisions follow the quantifier prefix, and this case does not arise.

With `-ccmin-mode=3`, learnt constraints are then minimized: a literal is
redundant if it can be resolved away, recursively, without introducing new
literals other than secondary literals that disappear by reduction.

Mode 1 still uses the older analysis (`analyze_qu`, `src/analyze_qu.cpp`), which can also be
selected in mode 0 with `--legacyanalyze` for comparison. Mode 2 uses
`analyze_ldq`.

### Prefix position of gate variables

The cost of step 2 above depends on how many primary literals are to the right
of a blocked literal. If the variables representing gates were quantified
innermost, this would be every gate literal in the constraint, and analysing a
conflict would amount to expanding gate definitions until only input
variables remain.

However, the value of a gate is a function of the variables it depends on, so
its variables can be quantified right after the innermost such variable
without changing the truth value of the formula. With `-early-tseitin` (the
default), the QCIR front end adds the variables of a gate to the quantifier
block that follows the innermost variable the gate depends on. Since gate
variables are not decision variables, this does not restrict the order of
decisions; quantifier blocks only have to be complete with respect to their
decision variables before the solver moves on to the next block (without
dependency learning).

## Cores

Benchmark runs (`bench/run.py`) use the upper half of the machine's cores, one job per core
(on 96 cores: `--cores 48-95 --jobs 48`); builds, fuzzing, proof checking and `tests/regress.sh` use
the lower half (`taskset -c 0-47`). Both are computed from the number of cores; see
`bench/README.md`.

### Dependencies by cones

The place of a gate variable in the prefix says that it depends on every
variable to its left, although the value of a gate is a function of the
variables in its cone only. With `--conedeps`, the existential variable of a
gate (the one used in clauses) depends on

- the universal variables in the cone of the gate, and
- the universal variables left of an existential variable in the cone
  (these are what the existential variables in the cone depend on),

and dually for the universal variable of the gate, which is used in cubes. A
literal is then reduced from a clause or cube when no variable of the other
quantifier in it depends on its variable, and conflict analysis only resolves
away the gate literals that depend on a literal it has to reduce. The second
item is needed: for `forall(u) exists(y)` and `g = and(y)`, the variable of
`g` depends on `u`, although `u` is not in the cone.

Each gate variable stores the innermost variable of the other quantifier up to
which it depends on everything (the innermost existential variable of the
cone, for the existential gate variable), and the list of the variables of
the cone beyond it. Lists of more than `--conelimit` variables are not stored;
such a gate variable depends on everything up to the innermost variable of its
cone, as without the option. Input variables keep the dependencies of their
place in the prefix.

With cones, conflict analysis can stop at an asserting gate literal while the
clause still contains many gate literals and the universal literals of earlier
decision levels, so learnt constraints are about twice as long as without the
option. Minimisation makes up for that, and the two belong together: at 900 s
on the 376 QCIR instances of the QBF Gallery set, `-dl --conedeps
--ccminmode=3` solved 215, `-dl --ccminmode=3` 206, `-dl --conedeps` 209 and
`-dl` 203, with `--conedeps --ccminmode=3` a third faster than `--conedeps`
alone and no slower than `-dl`.

`--ccminmode=3` uses the same dependencies: a literal is removed if resolving
it away only introduces literals that no remaining literal of the other
quantifier depends on.

All derivation steps go through the same reduction (learning, root-level
simplification, elimination, vivification), so the option combines with the
others in mode 0, and proofs can be written (`--proof`, `--check`): the proof
format defines reduction by these dependencies (`doc/proof-format.md`), and
`tests/qlrup_check.py` and the verified checker in Lean
([qu-check](https://github.com/fslivovsky/qu-check)) check it with the cones
computed from the circuit. There is no certificate
(`--cert`): literals of the outermost block can be reduced from constraints
that still contain gate variables, so the assignment the search ends with is
not necessarily a winning move. The older trace format (`--trace`) is not
available either.

## Testing

`ctest --preset release` (or `asan`, `debug`) runs the unit tests of `test/unit`, the format check
(`clang-format`), the comparison of the encoder with the original constraints of the baseline's
proofs, the tests of the benchmark statistics (`bench/test_compare.py`), the regression instances of
`tests/regressions/` (also with `--elim`) and a 20-seed run of `tests/regress.sh` over the plain solver
(matrix row `default`), `--dl` and the default configuration (row `shipped`). `tests/regress.sh` is the end-to-end driver: it compares verdicts with the
brute-force evaluator and the baseline, checks every proof with the Lean checker and asserts that the
fuzz instances reach restarts, reductions and garbage collection (`tests/matrix.txt` lists the
configurations). Examples:

```bash
tests/regress.sh -s 1:300 -M all ../miniqu-work/build/release/miniQU   # whole configuration matrix
tests/fuzz.sh ../miniqu-work/build/release/miniQU 1 100 -dl            # QCIR fuzzing
tests/fuzz_qdimacs.sh ../miniqu-work/build/release/miniQU 1 200 -dl    # QDIMACS fuzzing
tests/fuzz_cert.sh ../miniqu-work/build/release/miniQU 1 500           # -cert certificates
```

- `tests/qcir_fuzz.py` generates small random circuits (and CNFs) with a
  random prefix; the expected result is included as a comment.
- `tests/qcir_gen.py` generates instances from several scalable families.
- `tests/qcir_eval.py` evaluates a small QCIR instance by brute force.
- `tests/qdimacs2qcir.py` converts QDIMACS to QCIR.
- `tests/check_cert.py` validates the certificate printed by `--cert`.
- `bench/` holds the benchmark harness; see `bench/README.md`. `bench/cluster/` has Slurm
  templates (one run per node, or one job per instance with `merge.py`); the plan for them is in
  `doc/rewrite/HANDOFF.md`, section 3.

## License

miniQU is distributed under the MIT license, like MiniSat (see `LICENSE`).
`qbfuzz.py` and `qbfdd.py` are third-party tools with their own licenses.
