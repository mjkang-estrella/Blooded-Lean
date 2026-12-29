-- Must be rejected. Bit vector addition is modulo 2^8. True value: 4.
example : (5#8 + 255#8).toNat = 260 := by decide +kernel
