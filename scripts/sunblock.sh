#!/usr/bin/env bash
# Read an existing, trusted OMA proof and its prebuilt imports. Do not run Lake
# or write generated files in the source tree of the external project.
set -euo pipefail
source "$(dirname "$0")/env.sh"
proof=$(realpath "${1:?expected A038098 Lean source and prebuilt formal-conjectures directory}")
fc=$(realpath "${2:?expected prebuilt formal-conjectures directory}")
shift 2
[[ -f "$fc/.lake/build/lib/lean/OMAReductions/R_OeisA38098_conjecture1_R1.olean" ]] ||
    { echo 'Missing the prebuilt A038098 dependency' >&2; exit 1; }
cd "$ROOT"
{ head -420 "$proof"; echo 'end SunBlock'; } >.build/SunBlock.lean
echo '99fec21a8c47572bf946085d67aa41c843dbc03d9ba49c3f9a8269cd53d7a93b  .build/SunBlock.lean' | sha256sum -c -
LEAN_PATH=$(printf '%s:' "$fc"/.lake/{build/lib/lean,packages/*/.lake/build/lib/lean})
export LEAN_PATH=${LEAN_PATH%:}
if [[ ${1:-} == --profile ]]; then
    export BLOODED_PROFILE=1
    for mode in original shadow blood; do
        echo "$mode"
        BLOODED_KERNEL=$mode ./blooded-lean -j2 .build/SunBlock.lean
    done
elif [[ ${1:-} == --memory ]]; then
    shift
    scripts/memory.py .build/SunBlock.lean "$@"
else
    scripts/benchmark.py .build/SunBlock.lean "$@"
fi
