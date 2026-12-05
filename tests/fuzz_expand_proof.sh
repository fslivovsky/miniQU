#!/bin/bash
# Fuzz proofs of lazy expansion (src/expand.cpp, doc/proof-format.md
# "Extension"): the proof written with the given options must be verified
# by tests/qlrup_check.py with the solver's verdict.
#
# Usage: tests/fuzz_expand_proof.sh SOLVER FAMILY FIRST LAST [solver options...]
#   FAMILY: synth0 (tests/qcir_synth.py, exists-forall) or a family of
#   tests/qcir_gen.py with its size, as in 'reach:5' (several blocks)
#   (default options: --expand)
# Exit status 1 if a proof is not verified; the instance is kept in the
# current directory.
SOLVER=$(readlink -f "$1"); FAMILY=$2; A=$3; B=$4; shift 4
[ $# -gt 0 ] || set -- --expand
DIR=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
ok=0; bad=0; unsolved=0; expanded=0
for seed in $(seq "$A" "$B"); do
    if [ "$FAMILY" = synth0 ]; then python3 "$DIR/qcir_synth.py" "$seed" > "$T/f.qcir"
    else python3 "$DIR/qcir_gen.py" "${FAMILY%:*}" "$seed" "${FAMILY#*:}" > "$T/f.qcir"; fi
    out=$(timeout 60 "$SOLVER" -verb=1 "$@" --proof="$T/p" "$T/f.qcir" 2>&1); got=$?
    if [ $got != 10 ] && [ $got != 20 ]; then unsolved=$((unsolved + 1)); continue; fi
    [ "$(echo "$out" | awk '/^c stat expansions /{print $4}')" != 0 ] && expanded=$((expanded + 1))
    want="s VERIFIED TRUE"; [ $got = 20 ] && want="s VERIFIED FALSE"
    verdict=$(python3 "$DIR/qlrup_check.py" "$T/f.qcir" "$T/p" 2>&1 | head -1)
    if [ "$verdict" = "$want" ]; then ok=$((ok + 1)); else
        bad=$((bad + 1)); cp "$T/f.qcir" "expand-proof-$FAMILY-$seed.qcir"
        echo "seed $seed, exit $got: $verdict (expand-proof-$FAMILY-$seed.qcir)"
    fi
done
echo "verified $ok, failed $bad, unsolved $unsolved, runs that expanded $expanded"
[ $bad = 0 ]
