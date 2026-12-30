import Lean
open Lean
/-! Fresh environment where `String` is `Nat`. Lean does not compute with a string literal
as a number. -/
def c (n : Name) (us : List Level := []) := mkConst n us
def one := Level.succ .zero
def natT := c `Nat
def boolT := c `Bool
def arr (a b : Expr) := mkForall `a .default a b
def lam (a b : Expr) := mkLambda `a .default a b
def ind (n : Name) (type : Expr) (params : Nat) (cs : List (Name × Expr)) (us : List Name := []) : Declaration :=
  .inductDecl us params [{ name := n, type, ctors := cs.map fun (n, t) => { name := n, type := t } }] false
def df (n : Name) (type value : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
def add (a b : Expr) := mkApp2 (c `Nat.add) a b
def u := mkLevelParam `u
def listU (i : Nat) := mkApp (c `List [u]) (mkBVar i)
def chars := mkApp (c `List [.zero]) (c `Char)

def prelude : List Declaration := [
  ind `Nat (mkSort one) 0 [(`Nat.zero, natT), (`Nat.succ, arr natT natT)],
  ind `Bool (mkSort one) 0 [(`Bool.false, boolT), (`Bool.true, boolT)],
  ind `Eq (arr (mkSort u) (arr (mkBVar 0) (arr (mkBVar 1) (mkSort .zero)))) 2
    [(`Eq.refl, arr (mkSort u) (arr (mkBVar 0) (mkApp3 (c `Eq [u]) (mkBVar 1) (mkBVar 0) (mkBVar 0))))] [`u],
  df `Nat.add (arr natT (arr natT natT)) <| lam natT <| lam natT <|
    mkAppN (c `Nat.rec [one]) #[lam natT natT, mkBVar 1, lam natT (lam natT (mkApp (c `Nat.succ) (mkBVar 0))), mkBVar 0],
  df `isZero (arr natT boolT) <| lam natT <|
    mkAppN (c `Nat.rec [one]) #[lam natT boolT, c `Bool.true, lam natT (lam boolT (c `Bool.false)), mkBVar 0],
  ind `List (arr (mkSort (.succ u)) (mkSort (.succ u))) 1 [(`List.nil, arr (mkSort (.succ u)) (listU 0)),
    (`List.cons, arr (mkSort (.succ u)) (arr (mkBVar 0) (arr (listU 1) (listU 2))))] [`u],
  df `Char (mkSort one) natT,
  df `Char.ofNat (arr natT (c `Char)) (lam natT (mkBVar 0)),
  df `String (mkSort one) natT,
  -- the sum of the characters
  df `String.ofList (arr chars (c `String)) <| lam chars <|
    mkAppN (c `List.rec [one, .zero]) #[c `Char, lam chars natT, mkRawNatLit 0,
      lam (c `Char) (lam chars (lam natT (add (mkBVar 2) (mkBVar 0)))), mkBVar 0]]

#eval show IO Unit from do
  let mut env := (← mkEmptyEnvironment).toKernelEnv
  for d in prelude do
    match env.addDeclCore 0 0 d none with
    | .ok e => env := e
    | .error _ => throw (IO.userError s!"invalid {d.getNames}")
  let test (type e v : Expr) : IO Unit := do
    let d := .thmDecl { name := `t, levelParams := [], type := mkApp3 (c `Eq [one]) type e v, value := mkApp2 (c `Eq.refl [one]) type v }
    IO.println s!"{e} = {v}: {match env.addDeclCore 0 0 d none with | .ok _ => "accepted" | .error _ => "rejected"}"
  let ab := mkStrLit "ab"
  let char (n : Nat) (l : Expr) := mkApp3 (c `List.cons [.zero]) (c `Char) (mkApp (c `Char.ofNat) (mkRawNatLit n)) l
  let list := mkApp (c `String.ofList) (char 97 (char 98 (mkApp (c `List.nil [.zero]) (c `Char))))
  for n in [0, 194, 195, 196] do
    test natT ab (mkRawNatLit n)
    test natT list (mkRawNatLit n)
    test natT (add ab (mkRawNatLit 0)) (mkRawNatLit n)
    test natT (add (mkRawNatLit 0) ab) (mkRawNatLit n)
    test natT (add ab (mkRawNatLit 1)) (mkRawNatLit n)
    test natT (add list (mkRawNatLit 1)) (mkRawNatLit n)
  for b in [c `Bool.true, c `Bool.false] do
    test boolT (mkApp (c `isZero) ab) b
    test boolT (mkApp (c `isZero) list) b
