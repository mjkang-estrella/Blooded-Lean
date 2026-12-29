-- Must be rejected. The inherited structure occupies one field. True value: 3.
structure P where (x y : Nat)
structure Q extends P where z : Nat
example : ({ x := 1, y := 2, z := 3 } : Q).z = 2 := by decide +kernel
