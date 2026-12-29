-- Each of the nine BLean operations, including Lean's total division by zero.
example : Nat.add 12 23 = 35 := by decide +kernel
example : Nat.sub 2 9 = 0 := by decide +kernel
example : Nat.mul 2147483647 2147483647 = 4611686014132420609 := by decide +kernel
example : Nat.div 13 0 = 0 := by decide +kernel
example : Nat.mod 13 0 = 13 := by decide +kernel
example : Nat.land 22 11 = 2 := by decide +kernel
example : Nat.lor 22 11 = 31 := by decide +kernel
example : Nat.xor 22 11 = 29 := by decide +kernel
example : Nat.shiftRight 22 65 = 0 := by decide +kernel
-- The boundary and bignums must still use Lean.
example : Nat.add 2147483648 1 = 2147483649 := by decide +kernel
example : Nat.sub 18446744073709551616 1 = 18446744073709551615 := by decide +kernel
-- No custom tactic or flag is needed for definitional equality.
example : Nat.mul (Nat.add 1 2) 8 = 24 := rfl
