-- Must be rejected. The step sees the predecessor, from 0 to n-1. Shifting it by one gives 21. True value: 15.
example : @Nat.rec (fun _ => Nat) 0 (fun i r => r + i) 6 = 21 := by decide +kernel
