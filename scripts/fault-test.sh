#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$BUILD"
# Never link this stub into the production executable.
leanc -I. -o fault-test lean.o shell.o type_checker.o "$ROOT/tests/fault.c" -Wl,--export-dynamic
export LEAN_PATH="$LEAN_HOME/lib/lean" BLOODED_PROFILE=1
for source in Invalid InvalidFold InvalidList InvalidPacked; do
    unset INJECT_TRAP
    for mode in shadow blood; do
        if [[ $mode == blood ]]; then export INJECT_TRAP=1; fi
        log="fault-$source-$mode.log"
        rc=0
        BLOODED_KERNEL=$mode ./fault-test "$ROOT/tests/$source.lean" >"$log" 2>&1 || rc=$?
        [[ $rc == 1 ]] && grep -q 'is false' "$log" || { cat "$log"; exit 1; }
    done
    if [[ $source == Invalid ]]; then
        grep -q 'fallback=1 traps=1 mismatches=0' fault-Invalid-blood.log
    fi
    grep -q 'mismatches=1' "fault-$source-shadow.log"
    grep -Eq 'traps=[1-9][0-9]* mismatches=0' "fault-$source-blood.log"
done
echo "Scalar, fold, list and masked shift fault injection preserved rejection."
