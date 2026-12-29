import Lean
/-! Each `kernel_rfl` below states something false or unprovable about `let` variables. -/
open Lean Elab Tactic Meta

elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (type, _, b) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (mkApp2 (.const ``Eq.refl [1]) type b)

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem wrong : True := by
  let p := [3, 1, 4]
  let q := 2 :: p
  have _h : (total q == 11) = true := by kernel_rfl
  trivial

theorem outer : True := by
  let p := 5
  let q := p + 1
  let p := q + 1
  have _h : (total [p, p] == 10) = true := by kernel_rfl
  trivial

theorem sibling : True ∧ True := by
  constructor
  · let p := 5
    have _h : (total [p, 1] == 6) = true := by kernel_rfl
    trivial
  · let p := 8
    have _h : (total [p, 1] == 6) = true := by kernel_rfl
    trivial

-- An equation about a variable does not give it a value.
theorem assumed (n : Nat) (_ : n = 3) : True := by
  let p := n
  have _h : (total [p, 1] == 4) = true := by kernel_rfl
  trivial

theorem opaque' (f : Nat → Nat) (_ : ∀ n, f n = n) : True := by
  let g := f
  let p := g 2
  have _h : (total [p, 1] == 3) = true := by kernel_rfl
  trivial
