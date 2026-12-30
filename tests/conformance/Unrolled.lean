import Lean
open Lean Elab Tactic Meta

/-! The kernel compares structured results by their components. It unrolls these loops itself,
and the components are closed terms that contain all steps. Each step occurs in several places
and must be translated and evaluated once. `scripts/test.py` has a limit for the steps. -/
set_option maxRecDepth 1000000

/-- Prove `a = b` by `Eq.refl b` and leave the check to the kernel. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (type, _, b) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (mkApp2 (.const ``Eq.refl [1]) type b)

def flag (n : Nat) : Nat × Bool := (List.range n).foldl (fun st i => (i - 1, !st.2)) (1, false)
def count (n : Nat) : Nat × Nat :=
  (List.range n).foldl (fun st i => (st.2, if st.1 < i then st.2 + 1 else st.2)) (1, 5)
def both (n : Nat) : Nat × Nat :=
  (List.range n).foldl (fun st i => (match st.1 with | 0 => i | k + 1 => if st.2 < k then k else st.1 + 1,
    if st.1 < st.2 then st.1 + i % 3 else st.2 / 2)) (1, 5)
def swap (n : Nat) : Nat × Nat :=
  (List.range n).foldl (fun (a, b) i => let c := a + b * i; let d := c % 1000; (b, d + a / 7)) (1, 2)

example : flag 801 = (799, true) := by kernel_rfl
example : count 800 = (798, 799) := by kernel_rfl
example : both 800 = (1, 0) := by kernel_rfl
example : swap 500 = (976, 904) := by kernel_rfl
