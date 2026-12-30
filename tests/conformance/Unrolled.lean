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

-- A component that never changes, a step with nested conditions, and a function as state.
def constant (n : Nat) : Nat × Nat := (List.range n).foldl (fun s i => (s.1, (s.2 * s.1 + i) % 1009)) (4, 1)
def nested (n : Nat) : Nat × Nat := (List.range n).foldl (fun s i =>
  (if (if (if s.2 < i then s.2 else s.1) < i then s.2 else 2) < s.2 / 2 then i else s.1, s.1)) (3, 3)
def memory (n : Nat) : Nat × Nat :=
  let s := (List.range n).foldl (fun (s : (Nat → Nat) × Nat) i =>
    (fun j => if j = i % 5 then s.2 + 1 else s.1 j, (s.1 (i % 3) + s.2) % 101)) (fun _ => 1, 5)
  (s.1 3, s.2)

/-- A function that is only replaced under a condition. Both branches go on with the last one. -/
structure Store where
  last : Option Nat
  read : Nat → Nat
def request (i : Nat) : Option Nat := if i = 40 then some (i * 7) else none
def store (n : Nat) : Option Nat × Nat × Nat :=
  let s := (List.range n).foldl (fun (s : Store) i => { last := request i, read := match request i with
    | none => s.read
    | some v => fun j => if j = i % 7 then v else s.read j }) ⟨none, fun x => x + 1⟩
  (s.last, s.read 3, s.read 5)

/-- A loop in a pair, behind a bound that takes many steps to reduce. The machine must see
the loop and not build all pairs. -/
def twice (x : Nat) : Nat := (x, x).1
def far (x : Nat) : Nat := twice (twice (twice (twice (twice (twice (twice (twice x)))))))
def loop (n : Nat) : (Nat → Nat) × PUnit.{1} :=
  Nat.rec (fun a => a, ⟨⟩) (fun n r => (fun a => r.1 ((a * 3 + n) % 1009), ⟨⟩)) n

example : flag 801 = (799, true) := by kernel_rfl
example : count 800 = (798, 799) := by kernel_rfl
example : both 800 = (1, 0) := by kernel_rfl
example : swap 500 = (976, 904) := by kernel_rfl
example : constant 800 = (4, 820) := by kernel_rfl
example : nested 300 = (3, 3) := by kernel_rfl
example : memory 300 = (87, 13) := by kernel_rfl
example : (loop (far (far (far (far 100000))))).1 1 = 1004 := by decide +kernel
example : store 500 = (none, 4, 280) := by kernel_rfl
