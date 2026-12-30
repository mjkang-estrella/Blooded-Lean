import Lean
open Lean

/-! The kernel runs compiled code for `Lean.reduceBool` and `Lean.reduceNat` by name, even
if a module without the standard library defines them as ordinary functions. -/
def source := "prelude
import Init.Prelude
def Lean.reduceBool (b : Bool) : Bool := b
def Lean.reduceNat (n : Nat) : Nat := n
def no : Bool := false
@[implemented_by no] def it : Bool := true
def five : Nat := 5
@[implemented_by five] def itn : Nat := 3
def flag : Bool := it
def number : Nat := itn
"

unsafe def scenario : IO Unit := do
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "Names.lean") source
    let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["-o", "Names.olean", "Names.lean"], cwd := dir }
    unless out.exitCode == 0 do throw (IO.userError s!"invalid module {out.stdout}{out.stderr}")
    let paths ← searchPathRef.get
    searchPathRef.set (dir :: paths)
    let env := (← importModules #[{ module := `Names }] {} (loadExts := false)).toKernelEnv
    searchPathRef.set paths
    let test (what : String) (type e v : Expr) : IO Unit := do
      let theorem_ : TheoremVal := { name := `t, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) type e v,
                                     value := mkApp2 (mkConst ``Eq.refl [1]) type v }
      let verdict := match env.addDeclCore 0 0 (.thmDecl theorem_) none with | .ok _ => "accepted" | .error _ => "rejected"
      IO.println s!"{what} = {v}: {verdict}"
    let bool := mkConst ``Bool
    let nat := mkConst ``Nat
    let flag := mkApp (mkConst `Lean.reduceBool) (mkConst `flag)
    let number := mkApp (mkConst `Lean.reduceNat) (mkConst `number)
    for v in [mkConst ``Bool.true, mkConst ``Bool.false] do
      test "reduceBool flag" bool flag v
      test "or false (reduceBool flag)" bool (mkApp2 (mkConst ``or) (mkConst ``Bool.false) flag) v
      test "or false flag" bool (mkApp2 (mkConst ``or) (mkConst ``Bool.false) (mkConst `flag)) v
    for n in [3, 4, 5, 6] do
      test "reduceNat number" nat number (mkRawNatLit n)
      test "reduceNat number + 1" nat (mkApp2 (mkConst ``Nat.add) number (mkRawNatLit 1)) (mkRawNatLit n)
      test "number + 1" nat (mkApp2 (mkConst ``Nat.add) (mkConst `number) (mkRawNatLit 1)) (mkRawNatLit n)

#eval show IO Unit from do unsafe scenario
