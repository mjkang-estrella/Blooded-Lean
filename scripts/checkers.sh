#!/usr/bin/env bash
# Fetch the verified checkers of an official Lean release and build the exporter.
set -euo pipefail
source "$(dirname "$0")/env.sh"
dir=$BUILD/checkers
mkdir -p "$dir"
cd "$dir"

# con-leche and con-ron as released with Lean 4.37.0. They also read exports of
# earlier versions.
release=lean-4.37.0-linux
hash=7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43
if [[ ! -x bin/con-leche || ! -x bin/con-ron ]]; then
    command -v zstd > /dev/null || { echo "Install zstd first." >&2; exit 1; }
    [[ -f $release.tar.zst ]] || {
        curl --retry 3 -fsSL "https://github.com/leanprover/lean4/releases/download/v4.37.0/$release.tar.zst" -o "$release.part"
        mv "$release.part" "$release.tar.zst"
    }
    echo "$hash  $release.tar.zst" | sha256sum -c -
    tar --zstd -xf "$release.tar.zst" --strip-components=1 "$release/bin/con-leche" "$release/bin/con-ron"
    rm "$release.tar.zst"
fi

# The exporter has to match the version that wrote the .olean files.
rev=15f6055e299ad5b89345e533cc2192f4cc00f659
if [[ ! -d lean4export/.git ]]; then
    git clone -q --depth 1 --branch v4.33.0 https://github.com/leanprover/lean4export lean4export
fi
[[ $(git -C lean4export rev-parse HEAD) == "$rev" && -z $(git -C lean4export status --porcelain) ]] ||
    { echo "Unexpected revision or edits in $dir/lean4export" >&2; exit 1; }
(cd lean4export; env -u LEAN_PATH "$LEAN_HOME/bin/lake" build lean4export)
echo "Checkers in $dir"
