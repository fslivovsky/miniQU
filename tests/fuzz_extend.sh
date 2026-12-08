#!/bin/bash
# Fuzz the replacement of decision variables ('--decompose' with
# '--decomposedecision'; src/decompose.cpp, src/extend.cpp) on QDIMACS
# input, where every variable is a decision variable: random formulas of
# qbfuzz.py with equivalences added by tests/qdimacs_equiv.py.
#
# Usage: tests/fuzz_extend.sh SOLVER FIRST LAST [solver options...]
#
# Per seed a tiny and a large formula (the parameters of
# tests/fuzz_qdimacs.sh).  The verdict must be that of the same binary
# with '--no-decompose', and the certificate ('-cert') must pass
# tests/check_cert.py with that binary without options as the reference.
# The options are given to all runs; the default is
# '--decompose --decomposeint=1 --rootsimpdelay=0'.  Prints the counts and
# how many runs put a variable on the extension stack; exit status 1 on a
# difference or a bad certificate, with the instance kept in the current
# directory.
SOLVER=$(readlink -f "$1"); A=$2; B=$3; shift 3
[ $# -gt 0 ] || set -- --decompose --decomposeint=1 --rootsimpdelay=0
DIR=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
TINY="-v 14 -c 40 -s 4 -r 0.6 --min=2 --max=4"
LARGE="-v 70 -c 280 -s 3 -r 0.8 --min=4 --max=4"
ok=0; bad=0; active=0; valid=0; shape=0
for seed in $(seq "$A" "$B"); do
    for size in tiny large; do
        [ $size = tiny ] && params=$TINY || params=$LARGE
        f=$T/$size-$seed.qdimacs
        python3 "$DIR/../qbfuzz.py" --seed="$seed" $params |
            python3 "$DIR/qdimacs_equiv.py" "$seed" $((2 + seed % 5)) > "$f"
        timeout 60 "$SOLVER" -verb=0 "$@" --no-decompose --no-subsume "$f" > /dev/null 2>&1; want=$?
        out=$(timeout 60 "$SOLVER" -verb=1 "$@" "$f" 2>&1); got=$?
        echo "$out" | awk '/^c stat extensions /{n += $4} END {exit !n}' && active=$((active + 1))
        cert=$(python3 "$DIR/check_cert.py" --reference "$SOLVER" --timeout 60 "$SOLVER" "$f" "$@" 2>&1)
        case $cert in
            VALID*) valid=$((valid + 1)) ;;
            WELLFORMED*) shape=$((shape + 1)) ;;
            TIMEOUT* | UNDECIDED*) ;;
            *) want=cert ;;
        esac
        if [ "$want" = "$got" ] && { [ $want = 10 ] || [ $want = 20 ]; }; then
            ok=$((ok + 1))
        else
            bad=$((bad + 1)); cp "$f" "extend-fuzz-$size-$seed.qdimacs"
            echo "DIFFER $size $seed: without $want, with $* $got (extend-fuzz-$size-$seed.qdimacs)"
            echo "  $cert"
        fi
    done
done
echo "agree $ok, differ $bad, runs with an extension $active, certificates valid $valid, well-formed only $shape"
[ $bad = 0 ]
