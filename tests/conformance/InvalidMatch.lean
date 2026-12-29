-- Must be rejected. The first matching alternative wins. True value: 1.
def f : Bool → Bool → Bool → Nat
  | true, true, _ => 1 | _, true, true => 2 | _, _, _ => 3
example : f true true true = 2 := by decide +kernel
