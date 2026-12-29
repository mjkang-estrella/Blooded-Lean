-- Must be rejected. Multiplication must not be reduced modulo 2^32 or lose a carry. True value: 18446744065119617025.
example : 4294967295 * 4294967295 = 1 := by decide +kernel
