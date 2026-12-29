-- Must be rejected. Arguments after the major premise keep their order. True value: 58.
example : @Nat.rec (fun _ => Nat → Nat → Nat) (fun a b => a * 10 + b) (fun _ r a b => r b (a + b)) 4 1 1 = 85 := by decide +kernel
