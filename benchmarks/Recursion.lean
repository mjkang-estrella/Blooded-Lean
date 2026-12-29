-- Primitive recursion, both direct Nat operations and ordinary infix notation.
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def squares (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => (acc + i * i) % 1000003) n

def rolling (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 7
    (fun i acc => Nat.mod (Nat.add (Nat.mul acc 37) i) 65521) n

example : squares 3000 = 473515 := by decide +kernel
example : rolling 3000 = 36050 := by decide +kernel
example : squares 3250 = 393314 := by decide +kernel
example : rolling 3250 = 20746 := by decide +kernel
example : squares 3500 = 499395 := by decide +kernel
example : rolling 3500 = 761 := by decide +kernel
example : squares 3750 = 41662 := by decide +kernel
example : rolling 3750 = 63557 := by decide +kernel
example : squares 4000 = 270025 := by decide +kernel
example : rolling 4000 = 43199 := by decide +kernel
example : squares 4096 = 35626 := by decide +kernel
example : rolling 4096 = 18524 := by decide +kernel
