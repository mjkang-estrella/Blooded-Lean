-- Nat primitives that the kernel accelerates. All expected values were computed with Python integers.
-- Word boundaries: 0, 1, 2^31, 2^32, 2^62, 2^63, 2^64 and neighbours.
example : Nat.add 0 0 = 0 := by decide +kernel
example : Nat.add 0 1 = 1 := by decide +kernel
example : Nat.add 1 0 = 1 := by decide +kernel
example : Nat.add 2147483647 1 = 2147483648 := by decide +kernel
example : Nat.add 4294967295 1 = 4294967296 := by decide +kernel
example : Nat.add 4611686018427387903 1 = 4611686018427387904 := by decide +kernel
example : Nat.add 4611686018427387903 4611686018427387903 = 9223372036854775806 := by decide +kernel
example : Nat.add 9223372036854775807 1 = 9223372036854775808 := by decide +kernel
example : Nat.add 9223372036854775807 9223372036854775807 = 18446744073709551614 := by decide +kernel
example : Nat.add 9223372036854775808 9223372036854775808 = 18446744073709551616 := by decide +kernel
example : Nat.add 18446744073709551615 1 = 18446744073709551616 := by decide +kernel
example : Nat.add 18446744073709551615 18446744073709551615 = 36893488147419103230 := by decide +kernel
example : Nat.add 18446744073709551616 18446744073709551615 = 36893488147419103231 := by decide +kernel
example : Nat.sub 0 0 = 0 := by decide +kernel
example : Nat.sub 0 1 = 0 := by decide +kernel
example : Nat.sub 1 2 = 0 := by decide +kernel
example : Nat.sub 5 5 = 0 := by decide +kernel
example : Nat.sub 5 18446744073709551616 = 0 := by decide +kernel
example : Nat.sub 18446744073709551616 1 = 18446744073709551615 := by decide +kernel
example : Nat.sub 18446744073709551616 18446744073709551616 = 0 := by decide +kernel
example : Nat.sub 18446744073709551616 18446744073709551617 = 0 := by decide +kernel
example : Nat.sub 18446744073709551617 18446744073709551616 = 1 := by decide +kernel
example : Nat.sub 9223372036854775808 1 = 9223372036854775807 := by decide +kernel
example : Nat.sub 4611686018427387904 4611686018427387903 = 1 := by decide +kernel
example : Nat.sub 4294967296 1 = 4294967295 := by decide +kernel
example : Nat.sub 2147483648 2147483649 = 0 := by decide +kernel
example : Nat.sub 36893488147419103232 18446744073709551616 = 18446744073709551616 := by decide +kernel
example : Nat.mul 0 18446744073709551616 = 0 := by decide +kernel
example : Nat.mul 18446744073709551616 0 = 0 := by decide +kernel
example : Nat.mul 1 18446744073709551615 = 18446744073709551615 := by decide +kernel
example : Nat.mul 2147483648 2 = 4294967296 := by decide +kernel
example : Nat.mul 2147483648 2147483648 = 4611686018427387904 := by decide +kernel
example : Nat.mul 4294967296 1073741824 = 4611686018427387904 := by decide +kernel
example : Nat.mul 4294967296 2147483648 = 9223372036854775808 := by decide +kernel
example : Nat.mul 4294967296 4294967296 = 18446744073709551616 := by decide +kernel
example : Nat.mul 4294967295 4294967297 = 18446744073709551615 := by decide +kernel
example : Nat.mul 4611686018427387904 2 = 9223372036854775808 := by decide +kernel
example : Nat.mul 4611686018427387904 4 = 18446744073709551616 := by decide +kernel
example : Nat.mul 9223372036854775807 2 = 18446744073709551614 := by decide +kernel
example : Nat.mul 9223372036854775808 2 = 18446744073709551616 := by decide +kernel
example : Nat.mul 18446744073709551615 18446744073709551615 = 0xfffffffffffffffe0000000000000001 := by decide +kernel
example : Nat.mul 18446744073709551616 18446744073709551616 = 0x100000000000000000000000000000000 := by decide +kernel
example : Nat.mul 3037000500 3037000500 = 9223372037000250000 := by decide +kernel
example : Nat.div 0 0 = 0 := by decide +kernel
example : Nat.mod 0 0 = 0 := by decide +kernel
example : Nat.div 1 0 = 0 := by decide +kernel
example : Nat.mod 1 0 = 1 := by decide +kernel
example : Nat.div 7 0 = 0 := by decide +kernel
example : Nat.mod 7 0 = 7 := by decide +kernel
example : Nat.div 18446744073709551616 0 = 0 := by decide +kernel
example : Nat.mod 18446744073709551616 0 = 18446744073709551616 := by decide +kernel
example : Nat.div 0 7 = 0 := by decide +kernel
example : Nat.mod 0 7 = 0 := by decide +kernel
example : Nat.div 7 7 = 1 := by decide +kernel
example : Nat.mod 7 7 = 0 := by decide +kernel
example : Nat.div 6 7 = 0 := by decide +kernel
example : Nat.mod 6 7 = 6 := by decide +kernel
example : Nat.div 2147483648 2147483648 = 1 := by decide +kernel
example : Nat.mod 2147483648 2147483648 = 0 := by decide +kernel
example : Nat.div 4294967296 2147483648 = 2 := by decide +kernel
example : Nat.mod 4294967296 2147483648 = 0 := by decide +kernel
example : Nat.div 9223372036854775808 2 = 4611686018427387904 := by decide +kernel
example : Nat.mod 9223372036854775808 2 = 0 := by decide +kernel
example : Nat.div 9223372036854775807 9223372036854775808 = 0 := by decide +kernel
example : Nat.mod 9223372036854775807 9223372036854775808 = 9223372036854775807 := by decide +kernel
example : Nat.div 18446744073709551615 4294967295 = 4294967297 := by decide +kernel
example : Nat.mod 18446744073709551615 4294967295 = 0 := by decide +kernel
example : Nat.div 18446744073709551616 4294967296 = 4294967296 := by decide +kernel
example : Nat.mod 18446744073709551616 4294967296 = 0 := by decide +kernel
example : Nat.div 18446744073709551617 18446744073709551616 = 1 := by decide +kernel
example : Nat.mod 18446744073709551617 18446744073709551616 = 1 := by decide +kernel
example : Nat.div 18446744073709551615 18446744073709551616 = 0 := by decide +kernel
example : Nat.mod 18446744073709551615 18446744073709551616 = 18446744073709551615 := by decide +kernel
example : Nat.div 0xffffffffffffffffffffffffffffffff 18446744073709551617 = 18446744073709551615 := by decide +kernel
example : Nat.mod 0xffffffffffffffffffffffffffffffff 18446744073709551617 = 0 := by decide +kernel
example : Nat.div 0x80000000000000000000000000000000 3 = 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa := by decide +kernel
example : Nat.mod 0x80000000000000000000000000000000 3 = 2 := by decide +kernel
example : Nat.gcd 0 0 = 0 := by decide +kernel
example : Nat.gcd 0 5 = 5 := by decide +kernel
example : Nat.gcd 5 0 = 5 := by decide +kernel
example : Nat.gcd 1 18446744073709551616 = 1 := by decide +kernel
example : Nat.gcd 18446744073709551616 4294967296 = 4294967296 := by decide +kernel
example : Nat.gcd 18446744073709551615 4294967295 = 4294967295 := by decide +kernel
example : Nat.gcd 9223372036854775808 4611686018427387904 = 4611686018427387904 := by decide +kernel
example : Nat.gcd 6 4 = 2 := by decide +kernel
example : Nat.gcd 18446744073709551616 0 = 18446744073709551616 := by decide +kernel
example : Nat.gcd 0 18446744073709551616 = 18446744073709551616 := by decide +kernel
example : Nat.gcd 12345678901234567890 9876543210 = 90 := by decide +kernel
example : Nat.gcd 18446744073709551617 274177 = 274177 := by decide +kernel
example : Nat.gcd 2305843009213693951 2305843009213693951 = 2305843009213693951 := by decide +kernel
example : Nat.land 0 0 = 0 := by decide +kernel
example : Nat.lor 0 0 = 0 := by decide +kernel
example : Nat.xor 0 0 = 0 := by decide +kernel
example : Nat.land 0 18446744073709551615 = 0 := by decide +kernel
example : Nat.lor 0 18446744073709551615 = 18446744073709551615 := by decide +kernel
example : Nat.xor 0 18446744073709551615 = 18446744073709551615 := by decide +kernel
example : Nat.land 18446744073709551615 18446744073709551615 = 18446744073709551615 := by decide +kernel
example : Nat.lor 18446744073709551615 18446744073709551615 = 18446744073709551615 := by decide +kernel
example : Nat.xor 18446744073709551615 18446744073709551615 = 0 := by decide +kernel
example : Nat.land 9223372036854775808 9223372036854775807 = 0 := by decide +kernel
example : Nat.lor 9223372036854775808 9223372036854775807 = 18446744073709551615 := by decide +kernel
example : Nat.xor 9223372036854775808 9223372036854775807 = 18446744073709551615 := by decide +kernel
example : Nat.land 18446744073709551616 18446744073709551615 = 0 := by decide +kernel
example : Nat.lor 18446744073709551616 18446744073709551615 = 36893488147419103231 := by decide +kernel
example : Nat.xor 18446744073709551616 18446744073709551615 = 36893488147419103231 := by decide +kernel
example : Nat.land 18446744073709551617 1 = 1 := by decide +kernel
example : Nat.lor 18446744073709551617 1 = 18446744073709551617 := by decide +kernel
example : Nat.xor 18446744073709551617 1 = 18446744073709551616 := by decide +kernel
example : Nat.land 18446744073709551617 18446744073709551616 = 18446744073709551616 := by decide +kernel
example : Nat.lor 18446744073709551617 18446744073709551616 = 18446744073709551617 := by decide +kernel
example : Nat.xor 18446744073709551617 18446744073709551616 = 1 := by decide +kernel
example : Nat.land 12297829382473034410 6148914691236517205 = 0 := by decide +kernel
example : Nat.lor 12297829382473034410 6148914691236517205 = 18446744073709551615 := by decide +kernel
example : Nat.xor 12297829382473034410 6148914691236517205 = 18446744073709551615 := by decide +kernel
example : Nat.land 196765270119568550575 255 = 175 := by decide +kernel
example : Nat.lor 196765270119568550575 255 = 196765270119568550655 := by decide +kernel
example : Nat.xor 196765270119568550575 255 = 196765270119568550480 := by decide +kernel
example : Nat.land 4611686018427387904 4611686018427387905 = 4611686018427387904 := by decide +kernel
example : Nat.lor 4611686018427387904 4611686018427387905 = 4611686018427387905 := by decide +kernel
example : Nat.xor 4611686018427387904 4611686018427387905 = 1 := by decide +kernel
example : Nat.land 4294967295 2147483648 = 2147483648 := by decide +kernel
example : Nat.lor 4294967295 2147483648 = 4294967295 := by decide +kernel
example : Nat.xor 4294967295 2147483648 = 2147483647 := by decide +kernel
example : Nat.shiftLeft 0 0 = 0 := by decide +kernel
example : Nat.shiftLeft 0 1 = 0 := by decide +kernel
example : Nat.shiftLeft 0 62 = 0 := by decide +kernel
example : Nat.shiftLeft 0 63 = 0 := by decide +kernel
example : Nat.shiftLeft 0 64 = 0 := by decide +kernel
example : Nat.shiftLeft 0 65 = 0 := by decide +kernel
example : Nat.shiftLeft 0 128 = 0 := by decide +kernel
example : Nat.shiftLeft 1 0 = 1 := by decide +kernel
example : Nat.shiftLeft 1 1 = 2 := by decide +kernel
example : Nat.shiftLeft 1 62 = 4611686018427387904 := by decide +kernel
example : Nat.shiftLeft 1 63 = 9223372036854775808 := by decide +kernel
example : Nat.shiftLeft 1 64 = 18446744073709551616 := by decide +kernel
example : Nat.shiftLeft 1 65 = 36893488147419103232 := by decide +kernel
example : Nat.shiftLeft 1 128 = 0x100000000000000000000000000000000 := by decide +kernel
example : Nat.shiftLeft 3 0 = 3 := by decide +kernel
example : Nat.shiftLeft 3 1 = 6 := by decide +kernel
example : Nat.shiftLeft 3 62 = 13835058055282163712 := by decide +kernel
example : Nat.shiftLeft 3 63 = 27670116110564327424 := by decide +kernel
example : Nat.shiftLeft 3 64 = 55340232221128654848 := by decide +kernel
example : Nat.shiftLeft 3 65 = 110680464442257309696 := by decide +kernel
example : Nat.shiftLeft 3 128 = 0x300000000000000000000000000000000 := by decide +kernel
example : Nat.shiftLeft 9223372036854775808 0 = 9223372036854775808 := by decide +kernel
example : Nat.shiftLeft 9223372036854775808 1 = 18446744073709551616 := by decide +kernel
example : Nat.shiftLeft 9223372036854775808 62 = 0x20000000000000000000000000000000 := by decide +kernel
example : Nat.shiftLeft 9223372036854775808 63 = 0x40000000000000000000000000000000 := by decide +kernel
example : Nat.shiftLeft 9223372036854775808 64 = 0x80000000000000000000000000000000 := by decide +kernel
example : Nat.shiftLeft 9223372036854775808 65 = 0x100000000000000000000000000000000 := by decide +kernel
example : Nat.shiftLeft 9223372036854775808 128 = 0x800000000000000000000000000000000000000000000000 := by decide +kernel
example : Nat.shiftLeft 18446744073709551615 0 = 18446744073709551615 := by decide +kernel
example : Nat.shiftLeft 18446744073709551615 1 = 36893488147419103230 := by decide +kernel
example : Nat.shiftLeft 18446744073709551615 62 = 0x3fffffffffffffffc000000000000000 := by decide +kernel
example : Nat.shiftLeft 18446744073709551615 63 = 0x7fffffffffffffff8000000000000000 := by decide +kernel
example : Nat.shiftLeft 18446744073709551615 64 = 0xffffffffffffffff0000000000000000 := by decide +kernel
example : Nat.shiftLeft 18446744073709551615 65 = 0x1fffffffffffffffe0000000000000000 := by decide +kernel
example : Nat.shiftLeft 18446744073709551615 128 = 0xffffffffffffffff00000000000000000000000000000000 := by decide +kernel
example : Nat.shiftRight 0 0 = 0 := by decide +kernel
example : Nat.shiftRight 0 1 = 0 := by decide +kernel
example : Nat.shiftRight 0 62 = 0 := by decide +kernel
example : Nat.shiftRight 0 63 = 0 := by decide +kernel
example : Nat.shiftRight 0 64 = 0 := by decide +kernel
example : Nat.shiftRight 0 65 = 0 := by decide +kernel
example : Nat.shiftRight 0 66 = 0 := by decide +kernel
example : Nat.shiftRight 0 127 = 0 := by decide +kernel
example : Nat.shiftRight 0 2147483648 = 0 := by decide +kernel
example : Nat.shiftRight 0 4294967296 = 0 := by decide +kernel
example : Nat.shiftRight 0 9223372036854775808 = 0 := by decide +kernel
example : Nat.shiftRight 0 18446744073709551616 = 0 := by decide +kernel
example : Nat.shiftRight 1 0 = 1 := by decide +kernel
example : Nat.shiftRight 1 1 = 0 := by decide +kernel
example : Nat.shiftRight 1 62 = 0 := by decide +kernel
example : Nat.shiftRight 1 63 = 0 := by decide +kernel
example : Nat.shiftRight 1 64 = 0 := by decide +kernel
example : Nat.shiftRight 1 65 = 0 := by decide +kernel
example : Nat.shiftRight 1 66 = 0 := by decide +kernel
example : Nat.shiftRight 1 127 = 0 := by decide +kernel
example : Nat.shiftRight 1 2147483648 = 0 := by decide +kernel
example : Nat.shiftRight 1 4294967296 = 0 := by decide +kernel
example : Nat.shiftRight 1 9223372036854775808 = 0 := by decide +kernel
example : Nat.shiftRight 1 18446744073709551616 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 0 = 9223372036854775808 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 1 = 4611686018427387904 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 62 = 2 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 63 = 1 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 64 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 65 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 66 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 127 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 2147483648 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 4294967296 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 9223372036854775808 = 0 := by decide +kernel
example : Nat.shiftRight 9223372036854775808 18446744073709551616 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 0 = 18446744073709551615 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 1 = 9223372036854775807 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 62 = 3 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 63 = 1 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 64 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 65 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 66 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 127 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 2147483648 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 4294967296 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 9223372036854775808 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551615 18446744073709551616 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 0 = 18446744073709551616 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 1 = 9223372036854775808 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 62 = 4 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 63 = 2 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 64 = 1 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 65 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 66 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 127 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 2147483648 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 4294967296 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 9223372036854775808 = 0 := by decide +kernel
example : Nat.shiftRight 18446744073709551616 18446744073709551616 = 0 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 0 = 55340232221128654849 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 1 = 27670116110564327424 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 62 = 12 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 63 = 6 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 64 = 3 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 65 = 1 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 66 = 0 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 127 = 0 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 2147483648 = 0 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 4294967296 = 0 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 9223372036854775808 = 0 := by decide +kernel
example : Nat.shiftRight 55340232221128654849 18446744073709551616 = 0 := by decide +kernel
example : Nat.pow 0 0 = 1 := by decide +kernel
example : Nat.pow 0 1 = 0 := by decide +kernel
example : Nat.pow 0 64 = 0 := by decide +kernel
example : Nat.pow 1 0 = 1 := by decide +kernel
example : Nat.pow 1 100 = 1 := by decide +kernel
example : Nat.pow 2 0 = 1 := by decide +kernel
example : Nat.pow 2 1 = 2 := by decide +kernel
example : Nat.pow 2 31 = 2147483648 := by decide +kernel
example : Nat.pow 2 32 = 4294967296 := by decide +kernel
example : Nat.pow 2 62 = 4611686018427387904 := by decide +kernel
example : Nat.pow 2 63 = 9223372036854775808 := by decide +kernel
example : Nat.pow 2 64 = 18446744073709551616 := by decide +kernel
example : Nat.pow 2 65 = 36893488147419103232 := by decide +kernel
example : Nat.pow 3 40 = 12157665459056928801 := by decide +kernel
example : Nat.pow 3 41 = 36472996377170786403 := by decide +kernel
example : Nat.pow 10 18 = 1000000000000000000 := by decide +kernel
example : Nat.pow 10 19 = 10000000000000000000 := by decide +kernel
example : Nat.pow 10 20 = 100000000000000000000 := by decide +kernel
example : Nat.pow 4294967296 2 = 18446744073709551616 := by decide +kernel
example : Nat.pow 18446744073709551616 0 = 1 := by decide +kernel
example : Nat.pow 18446744073709551616 1 = 18446744073709551616 := by decide +kernel
example : Nat.pow 18446744073709551615 2 = 0xfffffffffffffffe0000000000000001 := by decide +kernel
example : Nat.pow 7 90 = 0x1950bd9b362e1f21a325a5d9eeb892d6962d104393b877caf58ef549916f7671 := by decide +kernel
example : Nat.beq 0 0 = true := by decide +kernel
example : Nat.ble 0 0 = true := by decide +kernel
example : Nat.beq 0 1 = false := by decide +kernel
example : Nat.ble 0 1 = true := by decide +kernel
example : Nat.beq 1 0 = false := by decide +kernel
example : Nat.ble 1 0 = false := by decide +kernel
example : Nat.beq 9223372036854775808 9223372036854775808 = true := by decide +kernel
example : Nat.ble 9223372036854775808 9223372036854775808 = true := by decide +kernel
example : Nat.beq 9223372036854775808 9223372036854775807 = false := by decide +kernel
example : Nat.ble 9223372036854775808 9223372036854775807 = false := by decide +kernel
example : Nat.beq 18446744073709551616 18446744073709551616 = true := by decide +kernel
example : Nat.ble 18446744073709551616 18446744073709551616 = true := by decide +kernel
example : Nat.beq 18446744073709551616 18446744073709551617 = false := by decide +kernel
example : Nat.ble 18446744073709551616 18446744073709551617 = true := by decide +kernel
example : Nat.beq 18446744073709551616 0 = false := by decide +kernel
example : Nat.ble 18446744073709551616 0 = false := by decide +kernel
example : Nat.beq 0 18446744073709551616 = false := by decide +kernel
example : Nat.ble 0 18446744073709551616 = true := by decide +kernel
example : Nat.beq 0x100000000000000000000000000000000 18446744073709551616 = false := by decide +kernel
example : Nat.ble 0x100000000000000000000000000000000 18446744073709551616 = false := by decide +kernel
example : Nat.log2 0 = 0 := by decide +kernel
example : Nat.log2 1 = 0 := by decide +kernel
example : Nat.log2 2 = 1 := by decide +kernel
example : Nat.log2 3 = 1 := by decide +kernel
example : Nat.log2 2147483647 = 30 := by decide +kernel
example : Nat.log2 2147483648 = 31 := by decide +kernel
example : Nat.log2 2147483649 = 31 := by decide +kernel
example : Nat.log2 4294967295 = 31 := by decide +kernel
example : Nat.log2 4294967296 = 32 := by decide +kernel
example : Nat.log2 4294967297 = 32 := by decide +kernel
example : Nat.log2 4611686018427387903 = 61 := by decide +kernel
example : Nat.log2 4611686018427387904 = 62 := by decide +kernel
example : Nat.log2 4611686018427387905 = 62 := by decide +kernel
example : Nat.log2 9223372036854775807 = 62 := by decide +kernel
example : Nat.log2 9223372036854775808 = 63 := by decide +kernel
example : Nat.log2 9223372036854775809 = 63 := by decide +kernel
example : Nat.log2 18446744073709551615 = 63 := by decide +kernel
example : Nat.log2 18446744073709551616 = 64 := by decide +kernel
example : Nat.log2 18446744073709551617 = 64 := by decide +kernel
example : Nat.log2 4 = 2 := by decide +kernel
example : Nat.log2 7 = 2 := by decide +kernel
example : Nat.log2 8 = 3 := by decide +kernel
example : Nat.log2 36893488147419103231 = 64 := by decide +kernel
example : Nat.log2 36893488147419103232 = 65 := by decide +kernel
example : Nat.log2 36893488147419103233 = 65 := by decide +kernel
example : Nat.succ 0 = 1 := by decide +kernel
example : Nat.succ 1 = 2 := by decide +kernel
example : Nat.succ 2 = 3 := by decide +kernel
example : Nat.succ 3 = 4 := by decide +kernel
example : Nat.succ 2147483647 = 2147483648 := by decide +kernel
example : Nat.succ 2147483648 = 2147483649 := by decide +kernel
example : Nat.succ 2147483649 = 2147483650 := by decide +kernel
example : Nat.succ 4294967295 = 4294967296 := by decide +kernel
example : Nat.succ 4294967296 = 4294967297 := by decide +kernel
example : Nat.succ 4294967297 = 4294967298 := by decide +kernel
example : Nat.succ 4611686018427387903 = 4611686018427387904 := by decide +kernel
example : Nat.succ 4611686018427387904 = 4611686018427387905 := by decide +kernel
example : Nat.succ 4611686018427387905 = 4611686018427387906 := by decide +kernel
example : Nat.succ 9223372036854775807 = 9223372036854775808 := by decide +kernel
example : Nat.succ 9223372036854775808 = 9223372036854775809 := by decide +kernel
example : Nat.succ 9223372036854775809 = 9223372036854775810 := by decide +kernel
example : Nat.succ 18446744073709551615 = 18446744073709551616 := by decide +kernel
example : Nat.succ 18446744073709551616 = 18446744073709551617 := by decide +kernel
example : Nat.succ 18446744073709551617 = 18446744073709551618 := by decide +kernel
example : Nat.pred 0 = 0 := by decide +kernel
example : Nat.pred 1 = 0 := by decide +kernel
example : Nat.pred 2147483648 = 2147483647 := by decide +kernel
example : Nat.pred 4294967296 = 4294967295 := by decide +kernel
example : Nat.pred 9223372036854775808 = 9223372036854775807 := by decide +kernel
example : Nat.pred 18446744073709551616 = 18446744073709551615 := by decide +kernel
example : Nat.pred 18446744073709551617 = 18446744073709551616 := by decide +kernel

-- One checksum over the full cross product per operation.
def edge : List Nat := [0, 1, 2, 3, 2147483647, 2147483648, 2147483649, 4294967295, 4294967296, 4294967297, 4611686018427387903, 4611686018427387904, 4611686018427387905, 9223372036854775807, 9223372036854775808, 9223372036854775809, 18446744073709551615, 18446744073709551616, 18446744073709551617]
def shifts : List Nat := [0, 1, 31, 32, 33, 62, 63, 64, 65, 127, 128, 129]
def crossSum (f : Nat → Nat → Nat) (xs ys : List Nat) : Nat :=
  xs.foldl (fun s a => ys.foldl (fun s b => (s * 1000003 + f a b) % 2305843009213693951) s) 0
def bit (b : Bool) : Nat := match b with | true => 1 | false => 0
example : crossSum Nat.add edge edge = 1102080235771658601 := by decide +kernel
example : crossSum Nat.sub edge edge = 148679800968727328 := by decide +kernel
example : crossSum Nat.mul edge edge = 1798797832075156120 := by decide +kernel
example : crossSum Nat.div edge edge = 375309848616298059 := by decide +kernel
example : crossSum Nat.mod edge edge = 2228641297093297809 := by decide +kernel
example : crossSum Nat.gcd edge edge = 1766992300994073551 := by decide +kernel
example : crossSum Nat.land edge edge = 1706066013236965335 := by decide +kernel
example : crossSum Nat.lor edge edge = 1701857231748387217 := by decide +kernel
example : crossSum Nat.xor edge edge = 2301634227725115833 := by decide +kernel
example : crossSum Nat.shiftLeft edge shifts = 814512900161220749 := by decide +kernel
example : crossSum Nat.shiftRight edge shifts = 1932990319651315445 := by decide +kernel
example : crossSum Nat.pow edge shifts = 45292296430529270 := by decide +kernel
example : crossSum (fun a b => bit (Nat.beq a b)) edge edge = 775923971597621987 := by decide +kernel
example : crossSum (fun a b => bit (Nat.ble a b)) edge edge = 859684674264578625 := by decide +kernel
example : crossSum (fun a b => bit (decide (a < b))) edge edge = 83760702666956638 := by decide +kernel
example : crossSum (fun a b => Nat.log2 (a * b)) edge edge = 979743421954418362 := by decide +kernel
