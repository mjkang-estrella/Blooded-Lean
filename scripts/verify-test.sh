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

cat > broken.lean <<'L'
theorem t : 1 = 2 := by decide
theorem x (h : 1 = 1) : 2 = 2 := rfl
theorem y (h : 1 = 1) : 2 = 2 := rfl
L
echo 'theorem t : 1 + 1 = 3 := sorry' > small.lean
echo 'theorem t : 1 + 1 = 2 := sorry' > two.lean
# Whoever can write to a file or connect to a socket can replace the exported statement.
cat > outside.lean <<'L'
import Lean
open Lean Elab Command
run_cmd liftCoreM do
  let some work := System.FilePath.parent (← getFileName) >>= (·.parent) | throwError "no folder"
  if ← (work / "statement").pathExists then throwError "The statement is visible."
  let find args := return (← IO.Process.output { cmd := "find", args }).stdout
  let found ← find #["/", "-type", "s", "-o", "-type", "p"]
  let files ← find #["/", "(", "-path", "/proc", "-o", "-path", "/dev", ")", "-prune", "-o",
    "-type", "f", "-writable", "-print"]
  let others := files.splitOn "\n" |>.filter fun f => f != "" && (f.splitOn "/proof/").length == 1
  unless found.isEmpty && others.isEmpty do throwError "{found}{others}"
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
# Lean puts the name of the module into the names of private and unnamed things.
open private 'private def f (n : Nat) : Nat := n + 1
instance : Add Bool := ⟨or⟩' 'f 1 = 2 ∧ true + false = true' 'private def f (n : Nat) : Nat := n + 1
instance : Add Bool := ⟨or⟩' '⟨rfl, rfl⟩'
open unnamed 'class Shape (α : Type) where area : α → Nat
instance : Shape Nat := ⟨fun _ => 1⟩
opaque o : Nat' 'Shape.area o = 1' 'class Shape (α : Type) where area : α → Nat
instance : Shape Nat := ⟨fun _ => 1⟩
opaque o : Nat' rfl
open empty 'opaque «» : Nat := 5' '«» = 7' 'def «» : Nat := 7' rfl
# Lean names the proofs inside of a statement after the first declaration that needs them. An
# imported statement avoids this.
claim='∀ (a : Array Nat) (h : a.size = 3), a[0] + a[1] = a[1] + a[0]'
open helper '' "$claim" "theorem helper : $claim := fun _ _ => Nat.add_comm _ _" helper
mkdir -p imports/Blooded
echo 'def Blooded.one := 1' > imports/Blooded/One.lean
open below 'import Blooded.One' 'Blooded.one = 1' 'import Blooded.One' rfl
echo "def Claim : Prop := $claim" > imports/Claim.lean
open import 'import Claim' Claim "import Claim
theorem helper : $claim := fun _ _ => Nat.add_comm _ _" helper
# A folder of imports with a module that has the name of the compiled statement.
mkdir stale
echo 'theorem t : 1 + 1 = 2 := sorry' > stale/BloodedVerdict.lean
echo 'theorem t : 1 + 1 = 2 := rfl' > two-right.lean
for f in imports/{Claim,Blooded/One} stale/BloodedVerdict; do
    "$LEAN_HOME/bin/lean" -R "${f%%/*}" -o "$f.olean" "$f.lean" > /dev/null
done

check() { # check <exit code> <pattern> <arguments>
    local want=$1 pattern=$2 code=0 out; shift 2
    out=$(env PATH=/usr/bin:/bin "$ROOT/scripts/verify.py" --jobs 2 "$@" 2>&1) || code=$?
    [[ $code == "$want" ]] && grep -Eq "$pattern" <<<"$out" ||
        { echo "FAILED (exit $code): $*"; echo "$out"; touch failed; return; }
    echo "ok: $*"
}
check 0 '^VERIFIED t by con-leche and con-ron$' statement.lean right.lean t &
check 0 '^VERIFIED t by con-leche and con-ron$' --together statement.lean right.lean t &
check 1 'the solution has no constant t' statement.lean name.lean t &
check 1 ':1:.*: error: ' statement.lean broken.lean t &
check 0 '^VERIFIED t by' two.lean outside.lean t &
check 1 'The statement is visible' --no-sandbox two.lean outside.lean t &
check 0 '^VERIFIED t by' two.lean locked.lean t &
LEAN_PATH=stale check 1 "solution's t has another type" small.lean two-right.lean t &
wait
check 0 '^VERIFIED t by' lemma-{open,closed}.lean t &
check 0 '^VERIFIED t by' same-{open,closed}.lean t &
check 0 '^VERIFIED t by' private-{open,closed}.lean t &
check 0 '^VERIFIED t by' unnamed-{open,closed}.lean t &
check 1 'constants that Lean generates' helper-{open,closed}.lean t &
LEAN_PATH=imports check 0 '^VERIFIED t by' import-{open,closed}.lean t &
LEAN_PATH=imports check 0 '^VERIFIED t by' below-{open,closed}.lean t &
check 1 'opaque constant `Float.sin` another value' float.lean prelude.lean t &
check 1 'opaque constant `` another value' empty-{open,closed}.lean t &
check 1 'is missing' nothing.lean right.lean t &
wait
for checker in con-leche con-ron; do
    only() { check 1 "$1" --checkers $checker "${@:2}" t; }
    only "solution's t has another type" statement.lean other.lean &
    only "solution's t has another type" statement.lean redefined.lean &
    only 'sorryAx' statement.lean hole.lean &
    only 'axiom.*\ba\b' statement.lean axiom.lean &
    only 'native_decide' statement.lean native.lean &
    only 'proof.ndjson: invalid: application type mismatch \[at theorem t,' false.lean skipped.lean &
    # Without `sorry` in the statement nothing would be compared.
    only 'has no theorem t with `sorry`' right.lean right.lean &
    wait
    only 'opaque constant `secret` another value' opaque-{open,closed}.lean &
    only 'opaque constant `secret` another value' opaque2-{open,closed}.lean &
    only 'opaque constant `f` another value' partial-{open,closed}.lean &
    only 'leaves open what this means: axiom Claim$' axiom-{open,closed}.lean &
    only 'leaves open what this means: def answer$' hole-{open,closed}.lean &
    only 'leaves open what this means: def p$' inside-{open,closed}.lean &
    wait
done
[[ ! -e failed ]]
