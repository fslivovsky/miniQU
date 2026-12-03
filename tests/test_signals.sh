#!/bin/bash
# Signals during the search (src/signal.cpp).
#
# Usage: tests/test_signals.sh SOLVER
#
# A run that is asked to stop must still print its result line, also when
# the signal arrives twice: GNU 'timeout' without '--foreground' sends
# SIGTERM to its child and then to the child's process group.  A second
# SIGINT must end the process at once.

SOLVER=$(readlink -f "$1")
DIR=$(cd "$(dirname "$0")" && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
failures=0

fail() { echo "FAIL $*"; failures=$((failures + 1)); }

# An instance that takes minutes (a pigeonhole-like random QCNF), so that the
# signal arrives during the search.
python3 "$DIR/qcir_gen.py" qcnf 1 300 5.0 > "$TMP/hard.qcir" 2> /dev/null ||
    { echo "cannot generate the instance"; exit 1; }

# 1. Plain 'timeout': the solver gets SIGTERM twice.
for i in 1 2 3; do
    timeout 2 "$SOLVER" -dl "$TMP/hard.qcir" > "$TMP/out" 2>&1
    code=$?
    [ $code -eq 124 ] || fail "timeout run $i: exit code $code, expected 124"
    grep -q '^INDETERMINATE$' "$TMP/out" || fail "timeout run $i: no INDETERMINATE line"
    grep -q '^c stat conflicts ' "$TMP/out" || fail "timeout run $i: no statistics"
    grep -q '^c interrupted$' "$TMP/out" && fail "timeout run $i: 'c interrupted'"
done

# 2. Several SIGTERM in a row, sent directly: exit code 0 and a result line.
"$SOLVER" -dl "$TMP/hard.qcir" > "$TMP/out" 2>&1 &
pid=$!
sleep 1
kill -TERM $pid; kill -TERM $pid; kill -TERM $pid
wait $pid
code=$?
[ $code -eq 0 ] || fail "repeated SIGTERM: exit code $code, expected 0"
grep -q '^INDETERMINATE$' "$TMP/out" || fail "repeated SIGTERM: no INDETERMINATE line"

# 3. The CPU limit (SIGXCPU, repeated by the kernel) ends the run the same way.
"$SOLVER" -dl -cpu-lim=1 "$TMP/hard.qcir" > "$TMP/out" 2>&1
code=$?
[ $code -eq 0 ] || fail "CPU limit: exit code $code, expected 0"
grep -q '^INDETERMINATE$' "$TMP/out" || fail "CPU limit: no INDETERMINATE line"

# 4. SIGINT after the request to stop ends the process at once (exit code
# 1), unless the solver has already come back by itself (exit code 0); which
# of the two happens depends on timing, so this only checks that the run
# ends with one of them.
"$SOLVER" -dl "$TMP/hard.qcir" > "$TMP/out" 2>&1 &
pid=$!
sleep 1
kill -TERM $pid; kill -INT $pid
wait $pid
code=$?
[ $code -eq 1 ] || [ $code -eq 0 ] || fail "SIGINT: exit code $code, expected 1 or 0"

[ $failures -eq 0 ] && echo "signal tests passed"
[ $failures -eq 0 ]
