#!/usr/bin/env bash
# Check the proof with official Lean and build the benchmark.
#   check.sh                only check
#   check.sh MODULE [NAME]  also time the evaluator on theorems of a compiled module in LEAN_PATH
set -euo pipefail
cd "$(dirname "$0")"
source ../../scripts/env.sh
out=$BUILD/evaluator
mkdir -p "$out"
for f in Spec Eval Sound Bench; do
    LEAN_PATH=$LEAN_HOME/lib/lean:$out "$LEAN_HOME/bin/lean" -o "$out/$f.olean" -c "$out/$f.c" $f.lean
done
[[ $# == 0 ]] && exit
"$LEAN_HOME/bin/leanc" -O3 -DNDEBUG -o "$out/bench" "$out"/{Bench,Eval,Spec}.c -rdynamic
ulimit -s unlimited
"$out/bench" "$@"
