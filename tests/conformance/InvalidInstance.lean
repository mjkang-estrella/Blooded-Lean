-- Must be rejected. User addition is not Nat.add. True value: 34.
example : @HAdd.hAdd Nat Nat Nat ⟨fun a b => a * 10 + b⟩ 3 4 = 7 := by decide +kernel
