# Reconstructing Q-resolution proofs from decision-list strategies

This experiment asks whether universal winning strategies extracted from Q-resolution proofs
(Balabanov–Jiang decision lists) can be validated faster by recovering the universal-reduction
steps they encode than by one monolithic SAT call on the matrix conjoined with a Tseitin
encoding of the strategy. The results are in [`doc/report.md`](doc/report.md).

## Requirements

- Python ≥ 3.10 with `python-sat` (PySAT; CaDiCaL 1.9.5 is the SAT backend everywhere) and,
  for plots, `matplotlib`: `pip install python-sat matplotlib`
- A C compiler (`cc`): `qrecon/up.c`, a small unit-propagation engine, is compiled on first use
- miniQU, built from this repository (`make r` at the root); override with `MINIQU=/path/to/miniQU`

## Pipeline

```bash
make -C ../.. r                                          # build miniQU
python3 scripts/generate.py --out bench                  # benchmark families (QDIMACS)
python3 scripts/run_experiments.py --instances bench --work work \
        --results results/main.jsonl --timeout 200 --jobs 3 --neg 1 --neg-max-rules 5000
python3 scripts/analyze.py results/main.jsonl --out results --timeout 200
```

Single steps:

```bash
python3 scripts/prepare.py INSTANCE.qdimacs --out work   # solve, replay, validate, extract
python3 scripts/run_config.py R4 INSTANCE.qdimacs work/NAME.dl [--order work/NAME.order] \
        [--timeout S] [--cert FILE --check-cert]
```

`prepare.py` runs `miniQU -trace` (Q-resolution mode: no dependency learning, mode 0) and
replays the trace into an explicit Q-resolution proof, which is checked step by step. The proof
is trimmed to the derivation of the empty clause, written in QRP format, read back and checked
again. The decision lists are then extracted from it. The proof is not passed to any
validation configuration. The global order of the reduction steps is written to a separate
`.order` file, which only R0 reads.

## QCIR input, QLRUP proofs, true and false formulas

QCIR instances (`*.qcir`, `*.qcir.gz`) are solved by the CaDiCaL-style rewrite of miniQU
(branch `rewrite/cadical-style`; binary given by `MINIQU_QCIR`) with a QLRUP proof
(`--proof`), using `--no-conedeps --no-expand --no-expanddual --mode=0`:

- The proof refers to the variables of the file and to its gates (numbered as in the proof
  format; xor and ite stand for three gates). `qrecon/qcir.py` turns the formula into the
  prenex CNF the proof talks about. Every gate variable is existential and is quantified right
  after the block of the innermost variable of its cone, which is how the solver reduces without
  `--conedeps`. The matrix is the Tseitin clauses of all gates (both directions) plus the output
  unit.
- **False formula:** the clause steps of the proof are replayed (`qrecon/qlrup.py`) into an
  explicit Q-resolution proof. The decision lists define the universal variables; they may
  mention gate variables that precede them.
- **True formula:** the term steps are replayed, negated, on the *dual* formula (quantifiers
  swapped, output negated), where a term is the negation of a clause and term resolution and
  existential reduction become resolution and universal reduction. The decision lists then
  define the existential variables of the formula: a winning existential strategy. All
  validation configurations work on the dual unchanged.
- The CNF a strategy refers to is written to `<work>/<name>.pcnf.qdimacs`; the driver uses it
  for every run. Steps of lazy expansion (`x`, `e`, `i`) and resolution on universal pivots
  (`--mode=1`) are rejected with an error, not silently included. A proof whose reductions need
  dependencies by cones either fails replay or is reported through the `mismatches` counter.
- QDIMACS input still goes through `miniQU -trace` (false formulas only). The trace of the
  rewrite (which lists the original clauses explicitly) is read as well.

`scripts/fuzz_qcir.py GENERATOR N` tests the whole chain on random QCIR with known truth
values, using `tests/qcir_fuzz.py` of the rewrite as the generator. For each instance it
solves, replays and checks the proof, extracts the strategy, and checks that strategy by brute
force against the circuit (`qrecon/qcir_eval.py`). B0, R0+ and R1 must also validate it.

## Layout

| File | |
|---|---|
| `qrecon/qbf.py` | QDIMACS, prefix order, legality of dependencies |
| `qrecon/proof.py` | explicit Q-resolution proofs, trace replay, QRP I/O and checking, trimming |
| `qrecon/strategy.py` | decision lists, Balabanov–Jiang extraction (`decomposed` / `simultaneous`) |
| `qrecon/baseline.py` | B0/B1: Tseitin encoding of the lists + one SAT call |
| `qrecon/recon.py` | R0–R6: reconstruction (options can be combined freely; see `CONFIGS`) |
| `qrecon/up.c`, `up.py` | unit-propagation engine for RUP checks over the clause database |
| `qrecon/cert.py` | checker for reconstruction certificates |
| `qrecon/qcir.py`, `qlrup.py` | QCIR parsing, prenex CNF per side (formula / dual), QLRUP replay |
| `qrecon/qcir_eval.py` | brute-force check of a strategy against the circuit (small formulas) |
| `qrecon/corrupt.py` | corrupted decision lists for negative tests |
| `scripts/` | generation, preparation, single runs, experiment driver, analysis |
| `results/` | machine-readable results (`results.csv`, `instances.csv`, `main.jsonl`), summary, plots |

## File formats

Decision lists (`.dl`), one block per universal variable, rules in list order:

```
d <u> <default>
r <u> <b> <l1> ... <lk> 0      if l1..lk are all false then u := b
```

The rule `r u b C` stands for the universal reduction `C ∨ ℓ → C`, where `ℓ` is the literal
on `u` that is false under `u = b`.

Global order (`.order`): `o <u> <j> <step>` means rule `j` of the list of `u` came from proof
step `step`. Rules with the same step come from one multi-literal reduction.

Certificates: see the docstring of `qrecon/cert.py` (RUP lemmas `l`, definitions of fresh
selector variables `a`/`o`, rule applications `u`).
