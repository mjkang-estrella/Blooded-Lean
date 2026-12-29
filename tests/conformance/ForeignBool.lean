import Lean
open Lean
/-! Fresh environment whose `Nat` declares `succ` before `zero`. -/
def c (n : Name) (us : List Level := []) := mkConst n us
def step (env : Kernel.Environment) (what : String) (d : Declaration) : IO Kernel.Environment := do
  match env.addDeclCore 0 0 d none with
  | .ok e => IO.println s!"accepted {what}"; return e
  | .error (.declTypeMismatch _ _ ty) => IO.println s!"REJECTED {what}: declaration type mismatch, value has type {ty}"; return env
  | .error (.unknownConstant _ n) => IO.println s!"REJECTED {what}: unknown constant {n}"; return env
  | .error (.other m) => IO.println s!"REJECTED {what}: {m}"; return env
  | .error _ => IO.println s!"REJECTED {what}"; return env
def ind (n : Name) (ty : Expr) (np : Nat) (cs : List (Name × Expr)) (us : List Name := []) : Declaration :=
  .inductDecl us np [{ name := n, type := ty, ctors := cs.map fun (n, t) => { name := n, type := t } }] false
def df (n : Name) (ty v : Expr) (us : List Name := []) : Declaration :=
  .defnDecl { name := n, levelParams := us, type := ty, value := v, hints := .abbrev, safety := .safe }
def th (n : Name) (ty v : Expr) (us : List Name := []) : Declaration :=
  .thmDecl { name := n, levelParams := us, type := ty, value := v }
def arr (a b : Expr) := mkForall `a .default a b
def lam (a b : Expr) := mkLambda `a .default a b
def natT := c `Nat
def boolT := c `Bool
def prop := mkSort .zero
def type1 := mkSort (.succ .zero)
def oneE := mkApp (c `Nat.succ) (c `Nat.zero)
def tt := c `Bool.true
def eqb (a b : Expr) := mkApp3 (c `Eq [.succ .zero]) boolT a b
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let env := env.toKernelEnv
  let env ← step env "Nat" <| ind `Nat type1 0 [(`Nat.zero, natT), (`Nat.succ, arr natT natT)]
  let env ← step env "Bool : Prop" <| ind `Bool prop 0 [(`Bool.false, boolT), (`Bool.true, boolT)]
  let u := mkLevelParam `u
  let env ← step env "Eq" <| ind `Eq (mkForall `α .default (mkSort u) (arr (mkBVar 0) (arr (mkBVar 1) prop))) 2
    [(`Eq.refl, mkForall `α .default (mkSort u) (mkForall `a .default (mkBVar 0) (mkApp3 (c `Eq [u]) (mkBVar 1) (mkBVar 0) (mkBVar 0))))] [`u]
  let env ← step env "f" <| df `f (arr natT boolT) <| lam natT <|
    mkAppN (c `Nat.rec [.zero]) #[lam natT boolT, c `Bool.false, lam natT (lam boolT tt), mkBVar 0]
  let _ ← step env "f 0 = true (proof irrelevance)" <| th `pi (mkApp3 (c `Eq [.zero]) boolT (mkApp (c `f) (c `Nat.zero)) tt) (mkApp2 (c `Eq.refl [.zero]) boolT tt)
