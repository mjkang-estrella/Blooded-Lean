-- Must be rejected. The bound itself is the only counterexample. True value: false.
example : ∀ x < 41, x * x ≠ 1600 := by decide +kernel
