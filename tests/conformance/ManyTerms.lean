import Lean
open Lean
/-! A loop after many terms that need a million nodes of translation. The loop runs long, so its
code must know the type and the addition on every level all the same. `scripts/test.py` has a
limit for the steps. -/

noncomputable def g0 {α : Type} [Add α] (x y : α) : α := x + y
run_cmd
  for j in [0:60] do
    Elab.Command.elabCommand (← `(noncomputable def $(mkIdent (.mkSimple s!"g{j+1}")) {α : Type} [Add α] (x y : α) : α := $(mkIdent (.mkSimple s!"g{j}")) (x + y) x))
def it : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, a => a
  | n + 1, f, a => it n f (f a % 1000003)

def nat := mkConst ``Nat
def eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a b
def refl (b : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b
def big (i : Nat) : Expr := Id.run do
  let mut e := mkRawNatLit i
  for _ in [0:1600] do e := .app (.lam `y nat (.bvar 0) .default) e
  return mkApp2 (mkConst ``Nat.ble) e (mkRawNatLit 5000)
run_cmd Elab.Command.liftTermElabM do
  let g ← instantiateMVars (← Elab.Term.elabTermAndSynthesize (← `(Nat.beq (it 1000 (fun a => g60 a 1) 1) 0)) none)
  let t := mkConst ``Bool.true
  let mut type := eq g (mkConst ``Bool.false)
  let mut proof := refl (mkConst ``Bool.false)
  for i in [0:400] do
    let a := eq (big i) t
    proof := mkApp4 (mkConst ``And.intro) a type (refl t) proof
    type := mkApp2 (mkConst ``And) a type
  addDecl (.thmDecl { name := `t, levelParams := [], type, value := proof })
