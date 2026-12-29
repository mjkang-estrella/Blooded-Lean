/-! Lean refuses these numerals and exponents, although the statements are true. -/
theorem p1 : 1 ^ (2 ^ 40) = 1 := by decide +kernel
theorem p0 : 0 ^ (2 ^ 40) = 0 := by decide +kernel
theorem p2 : 3 ^ (2 ^ 40) % 1 = 0 := by decide +kernel
theorem s0 : 0 <<< (2 ^ 40) = 0 := by decide +kernel
theorem s1 : 1 >>> (2 ^ 70) = 0 := by decide +kernel
theorem t : Nat.mod (Nat.pow (Nat.pow (id 3) 60001) 60001) 7 = 3 := by decide +kernel
theorem t' : (3 ^ 60001) ^ 60001 % 7 = 3 := by decide +kernel
example : ((3 ^ 65535) ^ 65535) % 7 = 6 := by decide +kernel
set_option exponentiation.threshold 100000000000
example : Nat.beq (1 ^ (2^40)) 1 = true := by decide +kernel
example : Nat.beq ((1 <<< (2^30 - 64)) >>> (2^30-64)) 1 = true := by decide +kernel
