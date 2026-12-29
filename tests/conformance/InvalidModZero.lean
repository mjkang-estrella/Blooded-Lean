-- Must be rejected. Reduction modulo zero returns the first operand. True value: 7.
example : 7 % 0 = 0 := by decide +kernel
