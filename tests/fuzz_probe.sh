#!/bin/bash
# Fuzz failed literal probing, equivalent literal substitution and
# subsumption ('--probe', '--decompose', '--subsume'; src/probe.cpp,
# src/decompose.cpp, src/subsume.cpp): the verdict with the given options
# must be that of the same binary with the three off.
#
# Usage: tests/fuzz_probe.sh SOLVER FAMILY FIRST LAST [solver options...]
#   FAMILY: synth0 (tests/qcir_synth.py, exists-forall) or a family of
#   tests/qcir_gen.py with its size, as in 'reach:5' (several blocks)
#   (default options: both on, a round of each after every conflict)
# The options are given to both runs, with '--no-probe --no-decompose
# --no-subsume' added to the reference run.  Prints the number of runs in which a round
# derived something; exit status 1 on a difference, with the instance kept
# in the current directory.
SOLVER=$(readlink -f "$1"); FAMILY=$2; A=$3; B=$4; shift 4
[ $# -gt 0 ] || set -- --probe --probepre --probeint=1 --decompose --decomposeint=1 --rootsimpdelay=0
DIR=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
ok=0; bad=0; active=0
for seed in $(seq "$A" "$B"); do
    if [ "$FAMILY" = synth0 ]; then python3 "$DIR/qcir_synth.py" "$seed" > "$T/f.qcir"
    else python3 "$DIR/qcir_gen.py" "${FAMILY%:*}" "$seed" "${FAMILY#*:}" > "$T/f.qcir"; fi
    timeout 60 "$SOLVER" -verb=0 "$@" --no-probe --no-decompose --no-subsume "$T/f.qcir" > /dev/null 2>&1; want=$?
    out=$(timeout 60 "$SOLVER" -verb=1 "$@" "$T/f.qcir" 2>&1); got=$?
    echo "$out" | awk '/^c stat (probeunits|probehbr\.|substituted\.|subsumed\.|strengthened\.)/{n += $4} END {exit !n}' && active=$((active + 1))
    if [ $want = $got ] && { [ $want = 10 ] || [ $want = 20 ]; }; then
        ok=$((ok + 1))
    else
        bad=$((bad + 1)); cp "$T/f.qcir" "probe-fuzz-$FAMILY-$seed.qcir"
        echo "DIFFER seed $seed: without $want, with $* $got (probe-fuzz-$FAMILY-$seed.qcir)"
        echo "$out" | grep -v '^c ' | head -5
    fi
done
echo "agree $ok, differ $bad, runs with a result of the rounds $active"
[ $bad = 0 ]
