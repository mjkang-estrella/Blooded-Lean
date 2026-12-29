/-! Lean refuses these numbers. The remainder would be known without them. -/
def power (a b k m : Nat) : Nat := (a * b) ^ k % m
theorem p1 : power 3 5 4000000000 7 = 1 := by decide +kernel
theorem p2 : power 0 5 4000000000 7 = 0 := by decide +kernel
def product (s a b m : Nat) : Nat := (1 <<< s) * (a * b) % m
theorem s1 : product (2 ^ 30 - 65) (2 ^ 61) (2 ^ 61) 7 < 7 := by decide +kernel
def sum (a k b m : Nat) : Nat := (b * b + a ^ k * b) % m
theorem s2 : sum 3 4000000000 5 1 = 0 := by decide +kernel
