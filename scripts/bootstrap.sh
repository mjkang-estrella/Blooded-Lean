#!/usr/bin/env bash
# With the official Lean release installed, provision Blood privately under .build.
set -euo pipefail
source "$(dirname "$0")/env.sh"
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'Linux x86-64 required' >&2; exit 1; }
mkdir -p "$BUILD/blood-0.0.26"
cd "$BUILD"
if [[ ! -f blood.tar.gz ]]; then
    curl --retry 3 -fsSL https://github.com/anomalyco/blood/releases/download/v0.0.26/blood-0.0.26-linux-x86_64.tar.gz -o blood.tar.gz.part
    mv blood.tar.gz.part blood.tar.gz
fi
echo '48d8559540831112ae35d5699db990eec5176566eee8e3ac29505fd34e62c1e6  blood.tar.gz' | sha256sum -c -
tar -xzf blood.tar.gz -C blood-0.0.26
exec "$ROOT/scripts/build.sh"
