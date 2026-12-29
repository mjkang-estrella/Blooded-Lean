-- Must be rejected. Index and accumulator are not interchangeable. Swapping them gives 21. True value: 58.
example : @Nat.rec (fun _ => Nat) 1 (fun i r => i + 2 * r) 5 = 21 := by decide +kernel
