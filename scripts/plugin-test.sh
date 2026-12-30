#!/usr/bin/env bash
# Load compiled Lean code into the patched executable and compare with stock Lean.
set -euo pipefail
source "$(dirname "$0")/env.sh"
mkdir -p "$BUILD/plugin"
cd "$BUILD/plugin"
cp "$ROOT"/tests/plugin/*.lean .
export LEAN_PATH="$LEAN_HOME/lib/lean:." BLOODED_PROFILE=1
lean -o Plug.olean -c Plug.c Plug.lean
leanc -O3 -fPIC -shared -DLEAN_EXPORTING -o libPlug.so Plug.c
lean -j2 --load-dynlib=./libPlug.so Use.lean >stock.log
for mode in original shadow blood; do
    BLOODED_KERNEL=$mode "$BUILD/blooded-lean" -j2 --load-dynlib=./libPlug.so Use.lean >"$mode.log" 2>"$mode.err" ||
        { cat "$mode.log" "$mode.err"; exit 1; }
    diff stock.log "$mode.log"
    [[ $mode == original ]] || grep -Eq '(delegated|compared)=[1-9]' "$mode.err"
done
echo "A plugin can free files that the machine has used."
