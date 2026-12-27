#!/bin/bash
# Runs one TLC check and judges it against what it is expected to show.
#
#   ci/run-check.sh CONFIG MODULE MODE MINUTES EXPECT
#
# MODE: full (must finish within MINUTES), bfs or sim (time-boxed: a
# timeout without a violation counts as a pass, and shows nothing deeper).
# EXPECT: pass, or the name of the invariant that must be violated (a
# mutant, or a gap the protocol states).
# TLA2TOOLS names tla2tools.jar; WORKERS and HEAP size the run.
set -u
cfg=$1 module=$2 mode=$3 min=$4 expect=$5
jar=${TLA2TOOLS:?set TLA2TOOLS to tla2tools.jar}
workers=${WORKERS:-4} heap=${HEAP:-10g}
cd "$(dirname "$0")/../models"
log=$(mktemp) st=$(mktemp -d)
trap 'rm -f "$log"' EXIT
extra=()
[ "$mode" = sim ] && extra=(-simulate -depth 200)
# A scenario configuration, and each targeted model, stops at its round or time bound, which is not a deadlock.
case "$cfg" in MC_s[0-9]*|MC_oneway_*|MC_fresh_*) extra+=(-deadlock) ;; esac
timeout "${min}m" java -XX:+UseParallelGC -Xmx"$heap" -cp "$jar" tlc2.TLC \
  -workers "$workers" -metadir "$st" -config "$cfg" ${extra[@]+"${extra[@]}"} "$module" > "$log" 2>&1
rc=$?
rm -rf "${st:?}"
violated=$(grep -m1 -o 'Invariant [A-Za-z0-9_]* is violated' "$log" | awk '{print $2}')
[ -z "$violated" ] && violated=$(grep -m1 -o 'Temporal properties were violated' "$log" >/dev/null && echo Temporal)
error=$(grep -m1 '^Error' "$log")
if [ -n "$violated" ]; then got="violated $violated"
elif grep -q 'No error has been found' "$log"; then got=pass
elif [ "$rc" = 124 ] && [ "$mode" != full ]; then got="pass (time-boxed, $min min: nothing deeper shown)"
elif [ "$rc" = 124 ]; then got="timeout after $min min"
else got="error: ${error:-TLC exit $rc}"
fi
echo "$cfg ($mode): $got; expected: $expect"
grep -E 'distinct states found|Progress\(' "$log" | tail -1
ok=false
case "$expect:$got" in
  pass:pass*) ok=true ;;
  *) [ "$got" = "violated $expect" ] && ok=true ;;
esac
if ! $ok; then
  echo "--- TLC output (last 120 lines) ---"; tail -120 "$log"
  exit 1
fi
[ -n "$violated" ] && { echo "--- the expected violation's trace ---"; sed -n '/is violated/,$p' "$log" | head -200; }
exit 0
