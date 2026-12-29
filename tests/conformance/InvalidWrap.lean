-- Must be rejected. Nat has no 64-bit wraparound. True value: 2^64.
example : (2^64 - 1) + 1 = 0 := by decide +kernel
