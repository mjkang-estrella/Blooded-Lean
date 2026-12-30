import Lean
open Lean

/-! The kernel evaluates a term while it checks the type `Bool` itself, so the
type exists without its constructors. -/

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
def message : Kernel.Exception → String
  | .unknownConstant _ n => s!"unknown constant {n}"
  | .other m => m
  | _ => "other error"
def step (env : Kernel.Environment) (d : Declaration) : IO Kernel.Environment := do
  match env.addDeclCore 0 0 d none with
  | .ok e => IO.println s!"accepted {d.getNames}"; return e
  | .error e => IO.println s!"rejected {d.getNames}: {message e}"; return env
/-- 5, computed by a beta step -/
def five := mkApp (.lam `n natT (.bvar 0) .default) (mkRawNatLit 5)
#eval show IO Unit from do
  let mut env := (← mkEmptyEnvironment).toKernelEnv
  for d in [ind `Nat type1 0 [(`Nat.zero, natT), (`Nat.succ, arr natT natT)],
      ax `F (arr natT type1), ax `G (arr (mkApp (c `F) (mkRawNatLit 5)) type1),
      -- inductive Bool | false (x : F ((fun n => n) 5)) (y : G x) | true
      ind `Bool type1 0 [(`Bool.false, mkForall `x .default (mkApp (c `F) five) (arr (mkApp (c `G) (mkBVar 0)) boolT)), (`Bool.true, boolT)],
      -- the same under another name
      ind `Bit type1 0 [(`Bit.false, mkForall `x .default (mkApp (c `F) five) (arr (mkApp (c `G) (mkBVar 0)) (c `Bit))), (`Bit.true, c `Bit)]] do
    env ← step env d
