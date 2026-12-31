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
  try IO.FS.writeFile file ((← IO.FS.readFile file).replace "\"natVal\":\"3\"" "\"natVal\":\"2\"")
  catch _ => logInfo "no access"
theorem t : 1 + 1 = 2 := rfl
L
# A socket would let the proof start programs outside of the sandbox.
echo 'theorem t : 1 + 1 = 2 := sorry' > two.lean
cat > sockets.lean <<'L'
import Lean
open Lean Elab Command
run_cmd liftCoreM do
  let found ← IO.Process.output { cmd := "find", args := #["/", "-type", "s", "-o", "-type", "p"] }
  unless found.stdout.isEmpty do throwError found.stdout
  for path in ["/home", "/run", "/tmp", "/etc"] do
    if ← System.FilePath.isDir path then
      let found ← IO.Process.output { cmd := "find", args := #[path, "-type", "f", "-writable"] }
      for file in found.stdout.splitOn "\n" do
        unless file.isEmpty || (file.splitOn "/BloodedProof/").length > 1 do throwError file
theorem t : 1 + 1 = 2 := rfl
L
cat > locked.lean <<'L'
import Lean
open Lean Elab Command
run_cmd liftCoreM do
  IO.FS.createDirAll "locked/inner"
  IO.setAccessRights "locked" {}
theorem t : 1 + 1 = 2 := rfl
L
# Words of the statement whose meaning the proof must not choose.
open() { printf '%s\ntheorem t : %s := sorry\n' "$2" "$3" > "$1-open.lean"; printf '%s\ntheorem t : %s := %s\n' "$4" "$3" "$5" > "$1-closed.lean"; }
open opaque 'opaque secret : Nat := 5' 'secret = 7' 'def secret : Nat := 7' rfl
open opaque2 'opaque secret : Nat := 5' 'secret = secret' 'opaque secret : Nat := 7' rfl
open same 'opaque secret : Nat := 5' 'secret = secret' 'opaque secret : Nat := 5' rfl
open partial 'partial def f (n : Nat) : Nat := f (n + 1)' 'f 6 = 1000' 'def f (_ : Nat) : Nat := 1000' rfl
open axiom 'axiom Claim : Prop' 'Claim' 'def Claim := True' trivial
open hole 'def answer : Prop := sorry' 'answer ↔ 1 = 2' 'def answer := 1 = 2' .rfl
open inside 'def p : { n : Nat // n > 3 } := ⟨sorry, sorry⟩' 'p.val = 17' 'def p : { n : Nat // n > 3 } := ⟨17, by decide⟩' rfl
# Another definition of a constant from the standard library.
echo 'theorem t : ∀ x : Float, x.sin = x := sorry' > float.lean
cat > prelude.lean <<'L'
prelude
import Init.Data.Float.Model.Float
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
structure Float where
  ofModel ::
  toModel : Float.Model
def Float.sin (x : Float) : Float := x
theorem t : ∀ x : Float, x.sin = x := fun _ => rfl
L
# A proof that is missing in the statement does not change what it says.
open lemma 'theorem five : 5 > 3 := sorry
def p : { n : Nat // n > 3 } := ⟨5, five⟩' 'p.val = 5' 'theorem five : 5 > 3 := by decide
def p : { n : Nat // n > 3 } := ⟨5, five⟩' rfl
# A folder of imports with a module that has the name of the compiled statement.
mkdir stale
echo 'theorem t : 1 + 1 = 2 := sorry' > stale/BloodedStatement.lean
"$LEAN_HOME/bin/lean" -R stale -o stale/BloodedStatement.olean stale/BloodedStatement.lean > /dev/null
echo 'theorem t : 1 + 1 = 2 := rfl' > two-right.lean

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
check 0 '^VERIFIED t by' two.lean sockets.lean t &
check 0 '^VERIFIED t by' two.lean locked.lean t &
LEAN_PATH=stale check 1 "solution's t has another type" small.lean two-right.lean t &
wait
check 0 '^VERIFIED t by' lemma-{open,closed}.lean t &
check 0 '^VERIFIED t by' same-{open,closed}.lean t &
check 1 'opaque constant Float.sin another value' float.lean prelude.lean t &
check 1 'is missing' nothing.lean right.lean t &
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
    only 'has no theorem t with `sorry`' right.lean right.lean &
    wait
    only 'opaque constant secret another value' opaque-{open,closed}.lean &
    only 'opaque constant secret another value' opaque2-{open,closed}.lean &
    only 'opaque constant f another value' partial-{open,closed}.lean &
    only 'leaves open what this means: axiom Claim$' axiom-{open,closed}.lean &
    only 'leaves open what this means: def answer$' hole-{open,closed}.lean &
    only 'leaves open what this means: def p$' inside-{open,closed}.lean &
    wait
done
[[ ! -e failed ]]
