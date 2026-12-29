import Lean
/-! The kernel turns `let` variables into free variables with a value. Computations
that mention them are still computations with closed values. -/
open Lean Elab Tactic Meta

/-- Prove `a = b` by `Eq.refl b` and leave the check to the kernel. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (type, _, b) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (mkApp2 (.const ``Eq.refl [1]) type b)

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs
def below (k : Nat) (xs : List Nat) : Bool := xs.all (· < k)

theorem chain : True := by
  let p := [3, 1, 4, 1, 5]
  let q := p ++ [9, 2, 6]
  let r := q.map (· + total p)
  have _h : (below 24 r && total r == 143) = true := by kernel_rfl
  have _i : total r = 143 := by kernel_rfl
  have _j : Nat.add (total r) (total q) = 174 := by kernel_rfl
  trivial

theorem functions (n : Nat) : n = n := by
  let k := 7
  let f := fun x => x * k + 1
  let g := fun x => f (f x)
  have _h : (g 3 == 155) = true := by kernel_rfl
  rfl

-- The type of a value can depend on another variable.
theorem dependent : True := by
  let n := 5
  let v : Fin n := ⟨3, by decide⟩
  let w : Fin (n + 1) := v.succ
  have _h : (w.val * n == 20) = true := by kernel_rfl
  trivial

-- The same name stands for different values.
theorem shadowed : True := by
  let p := 5
  have _h : (total [p, p] == 10) = true := by kernel_rfl
  let p := p + 1
  have _i : (total [p, p] == 12) = true := by kernel_rfl
  trivial

theorem siblings : True ∧ True := by
  constructor
  · let p := 5
    have _h : (total [p, 1] == 6) = true := by kernel_rfl
    trivial
  · let p := 8
    have _h : (total [p, 1] == 9) = true := by kernel_rfl
    trivial

-- These depend on a variable without a value, but Lean can still reduce them.
theorem unknown (n : Nat) (_ : n = 3) : True := by
  let p := n + 1
  let q := p + 1
  have _h : Nat.ble 2 q = true := by kernel_rfl
  have _j : (total [2, 3] == 5 || n == 3) = true := by kernel_rfl
  trivial

/-- `let x := 1; let x := x + x; …; rest x`, where `rest` uses a `have`. -/
def tower (depth : Nat) : Expr := Id.run do
  let nat := mkConst ``Nat
  let claim := mkApp3 (.const ``Eq [1]) (mkConst ``Bool)
    (mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkRawNatLit 0)) (mkRawNatLit (2 ^ depth))) (mkConst ``true)
  let mut e := .app (.lam `h claim (mkConst ``trivial) .default)
    (mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  for _ in [0:depth] do
    e := .letE `x nat (mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 0)) e false
  return .letE `x nat (mkRawNatLit 1) e false

run_meta addDecl <| .thmDecl { name := `towers, levelParams := [], type := mkConst ``True, value := tower 12 }
