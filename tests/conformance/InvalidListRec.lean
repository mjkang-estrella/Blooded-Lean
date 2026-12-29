-- Must be rejected. The tail and the recursive result are different minor premise arguments. True value: 12.
example : @List.rec Nat (fun _ => Nat) 0 (fun _ xs r => xs.length + 10 * r) [1, 2, 3] = 30 := by decide +kernel
