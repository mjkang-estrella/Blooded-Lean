import Lean
open Lean

/-! A long chain of definitions for any type with an addition. The code for the loop should
know the type and the addition on every level. `scripts/test.py` has a limit for the steps. -/

noncomputable def add {α : Type} [Add α] (x y : α) : α := x + y
run_cmd
  for i in [0:70] do
    let next := mkIdent (if i == 0 then `add else .mkSimple s!"add{i - 1}")
    Elab.Command.elabCommand (← `(noncomputable def $(mkIdent (.mkSimple s!"add{i}")) {α : Type} [Add α] (x y : α) : α := $next (x + y) x))

noncomputable def loop : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => loop n (add69 a n % 1000003)
example : Nat.beq (loop 1000 1) 623328 = true := by decide +kernel
example : Nat.beq (loop 1000 2) 0 = false := by decide +kernel
