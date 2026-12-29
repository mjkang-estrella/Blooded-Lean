-- Must be rejected. Shift counts are not taken modulo 64. True value: 0.
example : 5 >>> 64 = 5 := by decide +kernel
