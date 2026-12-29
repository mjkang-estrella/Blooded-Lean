-- Low three bits of (2^64+3) >>> 63 are 2. The fault stub returns 3.
example : Nat.land (Nat.shiftRight 18446744073709551619 63) 7 = 3 := by decide +kernel
