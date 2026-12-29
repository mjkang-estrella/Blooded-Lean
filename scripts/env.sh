# Source from bash. Resolve the compiler used to build the pinned static archives.
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD="$ROOT/.build"
export LEAN_HOME="${LEAN_HOME:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1}"
export PATH="$BUILD/blood-0.0.26:$LEAN_HOME/bin:$PATH"
if ! command -v blood >/dev/null; then
    export PATH="$HOME/.blood/bin:$PATH"
fi
LEAN_REV=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
[[ $("$LEAN_HOME/bin/lean" --githash) == "$LEAN_REV" ]] || {
    echo "Set LEAN_HOME to the official Linux Lean 4.33.1 installation" >&2; exit 1;
}
