import Lean
open Lean

/-! Every definition of a chain calls the next one, and terms enter the chain
everywhere. The code for one entry must not contain all definitions after it. The steps
count the work of the translation too, and `scripts/test.py` has a limit for them. -/

def size := 600
def nat := mkConst ``Nat
def entry (i : Nat) : Name := .num `entry i
def value (i : Nat) : Nat := (2088 * i + 1510) % 9973

run_cmd do
  let mut env ← getEnv
  for j in [0:size + 1] do
    let i := size - j
    let body := if j == 0 then mkRawNatLit 0 else
      mkApp4 (mkConst ``cond [1]) nat (mkApp2 (mkConst ``Nat.beq) (mkBVar 0) (mkRawNatLit (3 * i)))
        (mkRawNatLit (value i)) (mkApp (mkConst (entry (i + 1))) (mkBVar 0))
    let d := .defnDecl { name := entry i, levelParams := [], type := mkForall `n .default nat nat,
                         value := mkLambda `n .default nat body, hints := .regular (UInt32.ofNat (j + 1)), safety := .safe }
    match env.addDeclCore 0 1000 d none with
    | .ok e => env := e
    | .error _ => throwError "invalid"
  let mut sum := 0
  for i in [0:size] do
    let k := i + (7 * i) % (size - i)
    let n := 3 * k + (if i % 5 == 0 then 1 else 0)
    let some (.lit (.natVal v)) := (Kernel.whnf env {} (mkNatAdd (mkApp (mkConst (entry i)) (mkRawNatLit n)) (mkNatLit 1))).toOption
      | throwError "no value"
    unless v == (if i % 5 == 0 then 0 else value k) + 1 do throwError "wrong value"
    sum := sum + v
  IO.println s!"{sum}"
