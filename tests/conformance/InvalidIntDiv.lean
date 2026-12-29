-- Must be rejected. Int division rounds toward negative infinity here. True value: 4.
example : ((-7 : Int) / 2).natAbs = 3 := by decide +kernel
