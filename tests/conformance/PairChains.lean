import Lean
open Lean

/-! A chain of definitions, where each one gets the next one from a pair of functions behind
let variables. Calls with different numbers should use the same code and not become terms
with code of their own. `scripts/test.py` has a limit for the steps. -/

def size := 600
def nat := mkConst ``Nat
def fn := mkForall `n .default nat nat
def entry (i : Nat) : Name := .num `entry i
def value (i : Nat) : Nat := (2088 * i + 1510) % 9973
def step (a v : Nat) (f : Nat → Nat) (n : Nat) : Nat := cond (Nat.beq n a) v (f n)
def lit := mkRawNatLit
def app (f : Name) (xs : List Expr) := mkAppN (mkConst f) xs.toArray
def nx (i : Nat) := mkConst (entry (i + 1))
structure Pair where
  f : Nat → Nat
  g : Nat → Nat
def mk (i : Nat) : Expr := mkLet `a nat (lit (3 * i)) <| mkLet `p (mkConst ``Pair) (app ``Pair.mk [nx i, app ``step [mkBVar 0, lit (value i), nx i]]) <| mkLet `q (mkConst ``Pair) (mkBVar 0) <| mkApp (mkProj ``Pair 1 (mkBVar 0)) (mkBVar 3)
run_cmd do
  let mut env ← getEnv
  for j in [0:size + 1] do
    let i := size - j
    let body := if j == 0 then lit 0 else mk i
    let d := .defnDecl { name := entry i, levelParams := [], type := fn,
                         value := mkLambda `n .default nat body, hints := .regular (UInt32.ofNat (j + 1)), safety := .safe }
    match env.addDeclCore 0 1000 d none with
    | .ok e => env := e
    | .error _ => throwError "invalid"
  for i in [0:size] do
    let k := i + (7 * i) % (size - i)
    let n := 3 * k + (if i % 5 == 0 then 1 else 0)
    let some (.lit (.natVal v)) := (Kernel.whnf env {} (mkNatAdd (mkApp (mkConst (entry i)) (if i % 2 == 0 then mkRawNatLit n else mkNatLit n)) (mkNatLit 1))).toOption
      | throwError "no value"
    unless v == (if i % 5 == 0 then 0 else value k) + 1 do throwError "wrong value"
