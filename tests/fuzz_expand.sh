#!/bin/bash
# Fuzz lazy expansion ('--expand', src/expand.cpp): the verdict with the given
# options must be that of the same binary without expansion.  The corpus of
# tests/regress.sh has no instance of the form expansion applies to.
#
# Usage: tests/fuzz_expand.sh SOLVER FIRST LAST [solver options...]
#   (default options: --expand)
# Prints the number of runs that expanded at least once; exit status 1 on a
# difference, with the instance kept in the current directory.
SOLVER=$(readlink -f "$1"); A=$2; B=$3; shift 3
[ $# -gt 0 ] || set -- --expand
DIR=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
ok=0; bad=0; expanded=0
for seed in $(seq "$A" "$B"); do
    python3 "$DIR/qcir_synth.py" "$seed" > "$T/f.qcir"
    timeout 60 "$SOLVER" -verb=0 --no-expand --no-expanddual "$T/f.qcir" > /dev/null 2>&1; want=$?
    out=$(timeout 60 "$SOLVER" -verb=1 "$@" "$T/f.qcir" 2>&1); got=$?
    [ "$(echo "$out" | awk '/^c stat expansions /{print $4}')" != 0 ] && expanded=$((expanded + 1))
    if [ $want = $got ] && { [ $want = 10 ] || [ $want = 20 ]; }; then
        ok=$((ok + 1))
    else
        bad=$((bad + 1)); cp "$T/f.qcir" "expand-fuzz-$seed.qcir"
        echo "DIFFER seed $seed: without expansion $want, with $* $got (expand-fuzz-$seed.qcir)"
    fi
done
echo "agree $ok, differ $bad, runs that expanded $expanded"
[ $bad = 0 ]
