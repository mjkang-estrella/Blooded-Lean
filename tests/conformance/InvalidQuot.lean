-- Must be rejected. Quot.lift passes extra arguments after the quotient value. True value: 142.
example : Quot.lift (r := fun a b : Nat => a = b) (fun n m => n * 2 + m) (fun _ _ h => by rw [h]) (Quot.mk _ 21) 100 = 221 := by decide +kernel
