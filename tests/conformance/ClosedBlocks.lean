import Lean
open Lean

/-! The first two arguments of `pick` in `f` are suspended without variables of `f`, so all
uses of the code share their values, which are lists. The code stays for the next checker,
but the values must not. -/

def count : Nat → List Nat
  | 0 => []
  | n + 1 => match count n with
    | [] => [n]
    | x :: l => (x + 2) :: x :: l
def sum (l : List Nat) : Nat := l.foldl (· + ·) 0
/-- One of two values. The other one is not needed. -/
def pick (x y : List Nat) : Nat → List Nat
  | 0 => x
  | n + 1 => pick y x n
def f (n : Nat) : Nat :=
  n.rec 0 fun i r => r + (fun t u => sum (pick (match sum t with | 0 => [] | k + 1 => count k) (match sum u with | 0 => t | k + 1 => k :: u) i)) (count 2) (count 3)

run_cmd do
  let env ← getEnv
  for i in [0:20] do
    -- Other values take the place of the lists.
    for (term, value) in [(mkApp (mkConst ``f) (mkRawNatLit (i + 2)), 0), (mkApp (mkConst ``sum) (mkApp (mkConst ``count) (mkRawNatLit i)), 0)] do
      let some (.lit (.natVal v)) := (Kernel.whnf env {} (mkNatAdd term (mkNatLit 0))).toOption | throwError "no value"
      IO.println s!"{v}"
