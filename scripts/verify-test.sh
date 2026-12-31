#!/usr/bin/env bash
# scripts/verify.py must accept a right proof and refuse everything else.
set -euo pipefail
source "$(dirname "$0")/env.sh"
unset LEAN_PATH
dir=$(mktemp -d "$BUILD/verify-test.XXXXXX")
trap 'rm -r "$dir"' EXIT
cd "$dir"

echo 'theorem t : (List.range 300).foldl (· + ·) 0 = 44850 := sorry' > statement.lean
cat > right.lean <<'L'
theorem helper : (List.range 300).foldl (· + ·) 0 = 44850 := by decide +kernel
theorem t : (List.range 300).foldl (· + ·) 0 = 44850 := helper
L
cat > other.lean <<'L'
theorem t : (List.range 300).foldl (· + ·) 0 = 44850 ∨ True := .inr trivial
L
cat > hole.lean <<'L'
theorem t : (List.range 300).foldl (· + ·) 0 = 44850 := sorry
L
cat > axiom.lean <<'L'
axiom a : (List.range 300).foldl (· + ·) 0 = 44850
theorem t : (List.range 300).foldl (· + ·) 0 = 44850 := a
L
cat > native.lean <<'L'
theorem t : (List.range 300).foldl (· + ·) 0 = 44850 := by native_decide
L
cat > name.lean <<'L'
theorem u : (List.range 300).foldl (· + ·) 0 = 44850 := by decide +kernel
L
# The same text with another meaning of its words.
cat > redefined.lean <<'L'
def My.range (_ : Nat) : List Nat := [44850]
namespace My
theorem _root_.t : (My.range 300).foldl (· + ·) 0 = 44850 := by decide +kernel
end My
L
# What a wrong answer of the fast kernel would leave behind.
echo 'theorem t : (List.range 300).foldl (· + ·) 0 = 44851 := sorry' > false.lean
cat > skipped.lean <<'L'
import Lean
open Lean Meta Elab Command
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let p ← Term.elabTermEnsuringType (← `((List.range 300).foldl (· + ·) 0 = 44851)) (mkSort 0)
  Term.synthesizeSyntheticMVarsNoPostponing
  let p ← instantiateMVars p
  let inst ← synthInstance (mkApp (.const ``Decidable []) p)
  let refl := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
  addDecl (.thmDecl { name := `t, levelParams := [], type := p, value := mkApp3 (.const ``of_decide_eq_true []) p inst refl })
L

echo 'theorem t : 1 = 2 := by decide' > broken.lean
# The proof of another theorem, which tries to replace the statement by its own.
echo 'theorem t : 1 + 1 = 3 := sorry' > small.lean
cat > swap.lean <<'L'
import Lean
open Lean Elab Command
run_cmd liftCoreM do
  let some work := System.FilePath.parent (← getFileName) >>= (·.parent) | throwError "no folder"
  let file := work / "BloodedStatement.ndjson"
  let text ← IO.FS.readFile file
  let other := text.replace "\"natVal\":\"3\"" "\"natVal\":\"2\""
  if other == text then throwError "nothing to replace"
  try IO.FS.writeFile file other catch _ => logInfo "could not write"
theorem t : 1 + 1 = 2 := rfl
L

check() { # check <exit code> <pattern> <arguments>
    local want=$1 pattern=$2 code=0 out; shift 2
    out=$(env PATH=/usr/bin:/bin "$ROOT/scripts/verify.py" --jobs 2 "$@" 2>&1) || code=$?
    [[ $code == "$want" ]] && grep -Eq "$pattern" <<<"$out" ||
        { echo "FAILED (exit $code): $*"; echo "$out"; touch failed; return; }
    echo "ok: $*"
}
check 0 '^VERIFIED t by con-leche and con-ron$' statement.lean right.lean t &
check 1 'the solution has no constant t' statement.lean name.lean t &
check 1 'broken.lean does not compile' statement.lean broken.lean t &
check 1 "solution's t has another type" small.lean swap.lean t &
check 0 '^VERIFIED t by' --no-sandbox small.lean swap.lean t & # the attack is real without the sandbox
wait
for checker in con-leche con-ron; do
    only() { check 1 "$1" --checkers $checker "${@:2}" t; }
    only "solution's t has another type" statement.lean other.lean &
    only "solution's t has another type" statement.lean redefined.lean &
    only 'sorryAx' statement.lean hole.lean &
    only 'axiom.*\ba\b' statement.lean axiom.lean &
    only 'native_decide' statement.lean native.lean &
    only 'BloodedProof.ndjson: invalid: application type mismatch \[at theorem t,' false.lean skipped.lean &
    # Without `sorry` in the statement nothing would be compared.
    only 'is not a theorem with `sorry`' right.lean right.lean &
    wait
done
[[ ! -e failed ]]
