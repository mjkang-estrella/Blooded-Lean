-- Must be rejected. Bit 4999 of 2^5000 is clear. True value: 2.
example : (1 <<< 5000) >>> 4999 = 3 := by decide +kernel
