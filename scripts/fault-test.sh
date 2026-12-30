#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$BUILD"
# Never link this stub into the production executable.
leanc -I. -o fault-test lean.o shell.o type_checker.o "$ROOT/tests/fault.c" -Wl,--export-dynamic,--wrap=lean_compacted_region_free
export LEAN_PATH="$LEAN_HOME/lib/lean" BLOODED_PROFILE=1
for source in Invalid InvalidFold InvalidList InvalidPacked; do
    # Without protection the stub proves a false statement. This shows that the
    # test reaches the evaluator.
    BLOODED_KERNEL=blood ./fault-test "$ROOT/tests/$source.lean" >"fault-$source-wrong.log" 2>&1 ||
        { cat "fault-$source-wrong.log"; exit 1; }
    for mode in shadow blood; do
        log="fault-$source-$mode.log"
        rc=0
        if [[ $mode == blood ]]; then export INJECT_TRAP=1; else unset INJECT_TRAP; fi
        BLOODED_KERNEL=$mode ./fault-test "$ROOT/tests/$source.lean" >"$log" 2>&1 || rc=$?
        unset INJECT_TRAP
        [[ $rc == 1 ]] && grep -q 'is false' "$log" || { cat "$log"; exit 1; }
    done
    grep -Eq 'traps=0 mismatches=[1-9]' "fault-$source-shadow.log"
    grep -Eq 'delegated=0 .*traps=[1-9][0-9]* mismatches=0' "fault-$source-blood.log"
done
echo "Shadow mode reported wrong results. Traps fell back to the kernel and preserved rejection."
