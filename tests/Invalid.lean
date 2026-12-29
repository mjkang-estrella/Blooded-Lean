-- Negative control. Every mode must reject this declaration.
theorem wrong : Nat.mul 13 7 = 92 := by decide +kernel
