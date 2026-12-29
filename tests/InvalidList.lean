def weighted (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, a) :: xs => u % i * a + weighted u xs
def pairs : List (Nat × Nat) := [(3,10),(2,9),(100,12)]
example : weighted 5 pairs = 90 := by decide +kernel
