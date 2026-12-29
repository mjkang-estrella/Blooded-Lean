#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$BUILD"
# Never link this stub into the production executable.
leanc -I. -o fault-test lean.o shell.o type_checker.o "$ROOT/tests/fault.c" -Wl,--export-dynamic
export LEAN_PATH="$LEAN_HOME/lib/lean" BLOODED_PROFILE=1
unset INJECT_TRAP
for mode in shadow blood; do
    if [[ $mode == blood ]]; then export INJECT_TRAP=1; fi
    rc=0
    BLOODED_KERNEL=$mode ./fault-test "$ROOT/tests/Invalid.lean" > "fault-$mode.log" 2>&1 || rc=$?
    [[ $rc == 1 ]] && grep -q 'is false' "fault-$mode.log" || { cat "fault-$mode.log"; exit 1; }
done
grep -q 'mismatches=1' fault-shadow.log
grep -q 'fallback=1 traps=1 mismatches=0' fault-blood.log
echo "Shadow disagreement and Blood trap both preserved rejection."
