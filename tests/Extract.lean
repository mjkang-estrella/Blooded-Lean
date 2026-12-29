-- Unaligned reads must not mix two large numbers with the same low word.
def p : Nat := 18446744073709551619
def q : Nat := 55340232221128654851
example : Nat.land (Nat.shiftRight p 63) 7 = 2 ∧
          Nat.land (Nat.shiftRight q 63) 7 = 6 ∧
          Nat.land (Nat.shiftRight p 64) 15 = 1 ∧
          Nat.land (Nat.shiftRight q 64) 15 = 3 := by decide +kernel

-- Maximal immediate result, empty selection, and a shift beyond the end.
example : Nat.land (Nat.shiftRight 18446744073709551615 1) 9223372036854775807 =
    9223372036854775807 := by decide +kernel
example : Nat.land (Nat.shiftRight p 64) 0 = 0 := by decide +kernel
example : Nat.land (Nat.shiftRight p 4294967295) 31 = 0 := by decide +kernel

-- Large masks and counts use Lean's ordinary reduction.
example : Nat.land (Nat.shiftRight p 0) 18446744073709551616 =
    18446744073709551616 := by decide +kernel
example : Nat.land (Nat.shiftRight p 18446744073709551616) 15 = 0 := by decide +kernel
