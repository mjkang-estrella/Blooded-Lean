def ones (n : Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun _ acc => Nat.add acc 1) n
example : ones 32 = 33 := by decide +kernel
