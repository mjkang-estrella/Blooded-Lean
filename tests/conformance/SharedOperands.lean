/-! The condition of `mul` needs an argument before the rest does. The value of `w` must be
kept for both, also inside of a recursion. `scripts/test.py` counts the operations. -/

def P := 2 ^ 2000 + 12345
def mul (a b : Nat) : Nat := if P ≤ a || P ≤ b then P else a * b % P

def power (a : Nat) : Nat → Nat
  | 0 => a
  | k + 1 => let z := power a k; let w := mul z z; mul w a

example : power (3 ^ 1200) 100 % 1009 = 553 := by decide +kernel
