-- A single proof with many arithmetic reductions and no Mathlib import.
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def bounded (n : Nat) : Bool :=
  decide (Nat.mod (Nat.add (Nat.mul n n) 17) 257 < 257)

theorem bounded_range : (List.range 4096).all bounded = true := by
  decide +kernel
