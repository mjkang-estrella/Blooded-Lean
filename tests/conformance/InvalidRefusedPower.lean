/-! Lean refuses a power that is too large. The machine must not repeat the work
for every part of the term before Lean gets there, see `Declines.lean`. -/
def square : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => square n (a ^ 2)
example : square 1000 3 % 2 = 1 := by decide +kernel
example : square 3 3 = 6561 := by decide +kernel
