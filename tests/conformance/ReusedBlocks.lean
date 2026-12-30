import Lean
open Lean Elab Command
set_option Elab.async false

/-! The value of a closed part of a translation depends on constants. It must not
be used in another environment, even if the part itself stays the same. -/

noncomputable def g (n : Nat) : Nat := Nat.rec n (fun _ r => r + 1) 3
def one : Nat := 1

def nat : Expr := mkConst ``Nat
def defn (n : Name) (v : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := nat, value := v, hints := .regular 1, safety := .safe }
/-- `f = h + h + h`, the same object in every environment. -/
def shared : Declaration := defn `f <| mkApp4 (mkConst ``Nat.rec [1]) (.lam `x nat nat .default) (mkNatLit 0)
  (.lam `k nat (.lam `r nat (mkNatAdd (.bvar 0) (mkConst `h)) .default) .default) (mkNatLit 3)

run_cmd do
  let add (env : Environment) (d : Declaration) : CommandElabM Environment := do
    match env.addDeclCore 0 1000 d none with  -- checked as usual
    | .ok e => return e
    | .error e => throwError e.toMessageData {}
  -- g (f ^ one)
  let e := mkApp (.lam `x nat (mkApp (mkConst ``g) (mkApp2 (mkConst ``Nat.pow) (mkConst `f) (.bvar 0))) .default) (mkConst ``one)
  let equation (n : Nat) := mkApp3 (mkConst ``Eq [1]) nat (mkNatAdd (mkNatLit 0) e) (mkNatLit n)
  let refl (n : Nat) := mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit n)
  for h in [1, 2, 5] do
    let env ← add (← add (← getEnv) (defn `h (mkNatLit h))) shared
    for n in [6, 3 * h + 3] do
      let r := env.addDeclCore 0 1000 (.thmDecl { name := `t, levelParams := [], type := equation n, value := refl n }) none
      IO.println s!"h = {h}, value {3 * h + 3}: {if r.toOption.isSome then "accepted" else "rejected"} value = {n}"
