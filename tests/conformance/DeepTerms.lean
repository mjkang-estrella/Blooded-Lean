import Lean
/-! Deeply nested open terms, in one definition. The translation must give up early or finish. -/
open Lean
def nat := mkConst `Nat
/-- `(fun x => x + (x + (... + x))) 1` with n additions, compared with n+1 -/
def deep (op : Name) (n : Nat) : Expr := Id.run do
  let mut e := mkBVar 0
  for _ in [0:n] do e := mkApp2 (mkConst op) (mkBVar 0) e
  return mkApp (mkLambda `x .default nat e) (mkRawNatLit 1)
def msg : Kernel.Exception → String
  | .declTypeMismatch .. => "type mismatch" | .deterministicTimeout => "timeout" | .deepRecursion => "deep recursion"
  | .excessiveMemory => "memory" | .other m => m | _ => "other"
def test (what : String) (lhs rhs : Expr) (rec : USize := 0) : CoreM Unit := do
  let ty := mkApp3 (mkConst `Eq [1]) nat lhs rhs
  let d := Declaration.thmDecl { name := `deepTest, levelParams := [], type := ty, value := mkApp2 (mkConst `Eq.refl [1]) nat rhs }
  match (← getEnv).toKernelEnv.addDeclCore 0 rec d none with
  | .ok _ => IO.println s!"{what} accepted"
  | .error e => IO.println s!"{what} REJECTED: {msg e}"
/-- fun x => Nat.rec 0 (fun _ _ => Nat.rec 0 (fun _ _ => ... x) x) x -/
def deepRec (n : Nat) : Expr := Id.run do
  let mut e := mkNatLit 7
  e := mkRawNatLit 7
  for i in [0:n] do
    let j := n - i   -- number of enclosing recursors, including this one
    let step := mkLambda `n .default nat (mkLambda `ih .default nat e)
    e := mkAppN (mkConst `Nat.rec [1]) #[mkLambda `n .default nat nat, mkRawNatLit 0, step, mkBVar (2*(j-1))]
  return mkApp (mkLambda `x .default nat e) (mkRawNatLit 1)
/-- fun x => let x := x + x; let x := x + x; ... x -/
def deepLet (n : Nat) : Expr := Id.run do
  let mut e := mkBVar 0
  for _ in [0:n] do
    e := .letE `x nat (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 0)) (mkApp2 (mkConst ``Nat.mod) e (mkRawNatLit 1000)) false
  return mkApp (mkLambda `x .default nat e) (mkRawNatLit 0)
#eval show CoreM Unit from do
  for n in [250, 1000, 4000] do
    test s!"rec {n}" (deepRec n) (mkRawNatLit 7)
  for n in [100, 1000, 4000] do
    test s!"let {n}" (deepLet n) (mkRawNatLit 0)
  for n in [100, 1000] do
    test s!"add {n}" (deep ``Nat.add n) (mkRawNatLit (n+1))
