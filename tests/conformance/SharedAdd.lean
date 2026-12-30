import Lean
open Lean

/-! The same definition of `Nat.add` follows another constant, which is the usual
sum in one environment and always 0 in the other. The equations of addition must
hold in every environment where the machine uses them. -/

def c (n : Name) (us : List Level := []) := mkConst n us
def ind (n : Name) (ty : Expr) (np : Nat) (cs : List (Name × Expr)) (us : List Name := []) : Declaration :=
  .inductDecl us np [{ name := n, type := ty, ctors := cs.map fun (n, t) => { name := n, type := t } }] false
def df (n : Name) (ty v : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
def th (n : Name) (ty v : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type := ty, value := v }
def ax (n : Name) (ty : Expr) : Declaration := .axiomDecl { name := n, levelParams := [], type := ty, isUnsafe := false }
def arr (a b : Expr) := mkForall `a .default a b
def lam (a b : Expr) := mkLambda `a .default a b
def natT := c `Nat
def boolT := c `Bool
def type1 := mkSort (.succ .zero)
def u := mkLevelParam `u
def eqb (a b : Expr) := mkApp3 (c `Eq [.succ .zero]) boolT a b
def eqR (b : Expr) := mkApp2 (c `Eq.refl [.succ .zero]) boolT b
def prelude' : List Declaration := [
  ind `Nat type1 0 [(`Nat.zero, natT), (`Nat.succ, arr natT natT)],
  ind `Bool type1 0 [(`Bool.false, boolT), (`Bool.true, boolT)],
  ind `Eq (mkForall `α .default (mkSort u) (arr (mkBVar 0) (arr (mkBVar 1) (mkSort .zero)))) 2
    [(`Eq.refl, mkForall `α .default (mkSort u) (mkForall `a .default (mkBVar 0) (mkApp3 (c `Eq [u]) (mkBVar 1) (mkBVar 0) (mkBVar 0))))] [`u],
  df `isZero (arr natT boolT) <| lam natT <|
    mkAppN (c `Nat.rec [.succ .zero]) #[lam natT boolT, c `Bool.true, lam natT (lam boolT (c `Bool.false)), mkBVar 0]]
/-- `Nat.add a b = plus a b`, the same object in both environments. -/
def add := df `Nat.add (arr natT (arr natT natT)) <| lam natT <| lam natT <| mkApp2 (c `plus) (mkBVar 1) (mkBVar 0)
def usual := lam natT <| lam natT <|
  mkAppN (c `Nat.rec [.succ .zero]) #[lam natT natT, mkBVar 1, lam natT (lam natT (mkApp (c `Nat.succ) (mkBVar 0))), mkBVar 0]
def zero := lam natT <| lam natT <| mkRawNatLit 0

#eval show IO Unit from do
  for (what, plus) in [("the usual sum", usual), ("always 0", zero)] do
    let mut env := (← mkEmptyEnvironment).toKernelEnv
    for d in prelude' ++ [df `plus (arr natT (arr natT natT)) plus, add, ax `secret natT] do
      match env.addDeclCore 0 0 d none with
      | .ok e => env := e
      | .error _ => throw (IO.userError "invalid declaration")
    -- true = false, with `opaque hidden : Nat := 0` in place of the axiom
    let e := mkApp2 (c `Nat.add) (c `hidden) (mkRawNatLit 1)
    let eqn (a b : Expr) := mkApp3 (c `Eq [.succ .zero]) natT a b
    let mut bad := env
    let mut result := "proved true = false"
    for d in [.opaqueDecl { name := `hidden, levelParams := [], type := natT, value := mkRawNatLit 0, isUnsafe := false, all := [`hidden] },
        th `h (eqn e (mkRawNatLit 0)) (mkApp2 (c `Eq.refl [.succ .zero]) natT (mkRawNatLit 0)),
        th `t (eqb (mkApp (c `isZero) e) (c `Bool.false)) (eqR (c `Bool.false)),
        th `bad (eqb (c `Bool.true) (c `Bool.false)) <|
          mkAppN (c `Eq.rec [.zero, .succ .zero]) #[natT, e, mkLambda `x .default natT (mkLambda `h .default (eqn e (mkBVar 0))
            (eqb (mkApp (c `isZero) (mkBVar 1)) (c `Bool.false))), c `t, mkRawNatLit 0, c `h]] do
      match bad.addDeclCore 0 0 d none with
      | .ok e => bad := e
      | .error _ => result := s!"cannot prove {d.getNames}"; break
    IO.println s!"plus is {what}: {result}"
    for b in [`Bool.false, `Bool.true] do
      let t := th `t (eqb (mkApp (c `isZero) (mkApp2 (c `Nat.add) (c `secret) (mkRawNatLit 1))) (c b)) (eqR (c b))
      IO.println s!"plus is {what}: {if (env.addDeclCore 0 0 t none).toOption.isSome then "accepted" else "rejected"} isZero (secret + 1) = {b}"
