-- Must be rejected. An implication with a true premise and a false conclusion.
example : (4 < 5 → 3 < 3) ∧ 1 = 1 := by decide +kernel
