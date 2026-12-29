import Lean
open Lean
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
def lit (n : Nat) := mkRawNatLit n
def ff := c `Bool.false
def eqR (b : Expr) := mkApp2 (c `Eq.refl [.succ .zero]) boolT b
def eqn (a b : Expr) := mkApp3 (c `Eq [.succ .zero]) natT a b
def eqRn (b : Expr) := mkApp2 (c `Eq.refl [.succ .zero]) natT b
def ax (n : Name) (ty : Expr) (us : List Name := []) : Declaration := .axiomDecl { name := n, levelParams := us, type := ty, isUnsafe := false }
def u := mkLevelParam `u
def eqDecl := ind `Eq (mkForall `α .default (mkSort u) (arr (mkBVar 0) (arr (mkBVar 1) prop))) 2
    [(`Eq.refl, mkForall `α .default (mkSort u) (mkForall `a .default (mkBVar 0) (mkApp3 (c `Eq [u]) (mkBVar 1) (mkBVar 0) (mkBVar 0))))] [`u]
def natDecl := ind `Nat type1 0 [(`Nat.zero, natT), (`Nat.succ, arr natT natT)]
def boolDecl := ind `Bool type1 0 [(`Bool.false, boolT), (`Bool.true, boolT)]
def isZeroDecl := df `isZero (arr natT boolT) <| lam natT <|
    mkAppN (c `Nat.rec [.succ .zero]) #[lam natT boolT, tt, lam natT (lam boolT ff), mkBVar 0]
def s1 (e : Expr) := mkApp (c `Nat.succ) e
def base : IO Kernel.Environment := do
  let env ← mkEmptyEnvironment
  let env ← step env.toKernelEnv "Nat" natDecl
  let env ← step env "Bool" boolDecl
  let env ← step env "Eq" eqDecl
  step env "isZero" isZeroDecl
#eval show IO Unit from do
  IO.println "-- Nat.add recurses on its first argument"
  let env ← base
  let env ← step env "Nat.add" <| df `Nat.add (arr natT (arr natT natT)) <| lam natT <| lam natT <|
     mkAppN (c `Nat.rec [.succ .zero]) #[lam natT natT, mkBVar 0, lam natT (lam natT (s1 (mkBVar 0))), mkBVar 1]
  let env ← step env "secret" <| ax `secret natT
  let _ ← step env "isZero (secret + 1) = false" <| th `t (eqb (mkApp (c `isZero) (mkApp2 (c `Nat.add) (c `secret) (lit 1))) ff) (eqR ff)
#eval show IO Unit from do
  IO.println "-- Nat.add is an axiom"
  let env ← base
  let env ← step env "Nat.add" <| ax `Nat.add (arr natT (arr natT natT))
  let env ← step env "secret" <| ax `secret natT
  let _ ← step env "isZero (secret + 1) = false" <| th `t (eqb (mkApp (c `isZero) (mkApp2 (c `Nat.add) (c `secret) (lit 1))) ff) (eqR ff)
#eval show IO Unit from do
  IO.println "-- Nat.add ignores its second argument"
  let env ← base
  let env ← step env "Nat.add" <| df `Nat.add (arr natT (arr natT natT)) <| lam natT <| lam natT <| mkBVar 1
  let env ← step env "secret" <| ax `secret natT
  let _ ← step env "isZero (succ secret + 1) = false" <| th `t (eqb (mkApp (c `isZero) (mkApp2 (c `Nat.add) (s1 (c `secret)) (lit 1))) ff) (eqR ff)
  let _ ← step env "isZero (secret + 1) = false" <| th `t (eqb (mkApp (c `isZero) (mkApp2 (c `Nat.add) (c `secret) (lit 1))) ff) (eqR ff)
#eval show IO Unit from do
  IO.println "-- Nat.add is constant zero"
  let env ← base
  let env ← step env "Nat.add" <| df `Nat.add (arr natT (arr natT natT)) <| lam natT <| lam natT <| lit 0
  let env ← step env "secret" <| ax `secret natT
  let _ ← step env "isZero (secret + 1) = true" <| th `t (eqb (mkApp (c `isZero) (mkApp2 (c `Nat.add) (c `secret) (lit 1))) tt) (eqR tt)
  let _ ← step env "isZero (secret + 1) = false" <| th `t (eqb (mkApp (c `isZero) (mkApp2 (c `Nat.add) (c `secret) (lit 1))) ff) (eqR ff)
#eval show IO Unit from do
  IO.println "-- Nat.add is an axiom. secret + 1 = 0 cannot be refuted, because only sums of literals compute."
  let env ← base
  let env ← step env "Nat.add" <| ax `Nat.add (arr natT (arr natT natT))
  let env ← step env "secret" <| ax `secret natT
  let e := mkApp2 (c `Nat.add) (c `secret) (lit 1)
  let env ← step env "axiom h : secret + 1 = 0" <| ax `h (eqn e (lit 0))
  let env ← step env "t : isZero (secret + 1) = false" <| th `t (eqb (mkApp (c `isZero) e) ff) (eqR ff)
  let _ ← step env "true = false" <| th `bad (eqb tt ff) <|
    mkAppN (c `Eq.rec [.zero, .succ .zero]) #[natT, e, mkLambda `x .default natT (mkLambda `h .default (eqn e (mkBVar 0)) (eqb (mkApp (c `isZero) (mkBVar 1)) ff)), c `t, lit 0, c `h]
/-! No type is called `Bool`, but there are constants called `Bool.true` and `Bool.false`. -/
#eval show IO Unit from do
  IO.println "-- Bool.true is a number"
  let env ← mkEmptyEnvironment
  let env ← step env.toKernelEnv "Nat" natDecl
  let env ← step env "Eq" eqDecl
  let env ← step env "Bool.true := 5" <| df `Bool.true natT (lit 5)
  let env ← step env "pred" <| df `pred (arr natT natT) <| lam natT <|
    mkAppN (c `Nat.rec [.succ .zero]) #[lam natT natT, lit 0, lam natT (lam natT (mkBVar 1)), mkBVar 0]
  let _ ← step env "pred 6 = Bool.true" <| th `t (eqn (mkApp (c `pred) (lit 6)) tt) (eqRn tt)
#eval show IO Unit from do
  IO.println "-- Bool.true and Bool.false are proofs"
  let env ← mkEmptyEnvironment
  let env ← step env.toKernelEnv "Nat" natDecl
  let P := c `P
  let env ← step env "P : Prop" <| ind `P prop 0 [(`Bool.false, P), (`Bool.true, P)]
  let env ← step env "Eq" eqDecl
  let env ← step env "f" <| df `f (arr natT P) <| lam natT <|
    mkAppN (c `Nat.rec [.zero]) #[lam natT P, ff, lam natT (lam P tt), mkBVar 0]
  let _ ← step env "f 0 = Bool.true (proof irrelevance)" <| th `pi (mkApp3 (c `Eq [.zero]) P (mkApp (c `f) (c `Nat.zero)) tt) (mkApp2 (c `Eq.refl [.zero]) P tt)
