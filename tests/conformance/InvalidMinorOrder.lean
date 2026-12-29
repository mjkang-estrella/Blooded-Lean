-- Must be rejected. Bool.rec takes the false case first. True value: 2.
example : @Bool.rec (fun _ => Nat) 1 2 true = 1 := by decide +kernel
