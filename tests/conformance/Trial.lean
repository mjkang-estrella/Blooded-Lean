/-! Lean recognizes the repeated calls below by the terms of their arguments. The
machine does not, and leaves the program to Lean after a while. -/
def step (s : Int × Int) : Int × Int := (-s.2, s.1)
def walk : Nat → Int × Int → Int × Int → Nat
  | 0, s, t => (if s = (0, 1) then 1 else 0) + (if t = (0, 1) then 1 else 0)
  | n + 1, s, t => (walk n (step s) t + walk n s (step t)) % 1000003
theorem walks : walk 40 (1, 0) (0, 1) ≠ 1000004 := by decide +kernel
theorem again : walk 41 (1, 0) (0, 1) ≠ 1000005 := by decide +kernel
