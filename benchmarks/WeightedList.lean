-- Reuse a fixed coefficient table for many inputs. The zero divisor checks
-- Lean's Nat.mod definition, and the large coefficient exceeds the scalar ABI.
def weightedSum (x : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d,w) :: xs => (x % d) * w + weightedSum x xs

def weights : List (Nat × Nat) :=
  [(0,3000000000), (3,21), (4,8), (5,90), (6,11), (7,1), (8,36), (9,5),
   (10,39), (11,18), (12,6), (13,64), (14,13), (15,23), (16,48), (17,51)]

set_option maxHeartbeats 4000000 in
example : (List.range 512).all (fun i =>
    decide (weightedSum i weights < 1536000000000)) = true := by
  decide +kernel
