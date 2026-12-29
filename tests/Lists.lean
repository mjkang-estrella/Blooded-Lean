-- Multiple closed lists with the same function and two different functions
-- with the same table must never share a residual program.
def weighted (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, a) :: xs => u % i * a + weighted u xs

def pairs : List (Nat × Nat) := [(3,10),(2,9),(100,12)]
def more : List (Nat × Nat) := [(0,10000000000),(3,9)]
def huge : List (Nat × Nat) := [(0,4611686018427387903)]

def other (u : Nat) : List (Nat × Nat) → Nat
  | [] => 7
  | (i, a) :: xs => (u + i) / a + other u xs

example : weighted 5 pairs = 89 ∧ weighted 5 more = 50000000018 ∧ other 5 pairs = 15 := by
  decide +kernel
example : (List.range 100).all (fun i => decide (weighted i pairs < 2000)) = true := by
  decide +kernel
-- Intermediate results outside the 62-bit range must return to Lean.
example : weighted 2 huge = 9223372036854775806 := by decide +kernel

def byInput (u : Nat) : List Nat → Nat
  | [] => 0
  | i :: xs => (if u < i then i else 0) + byInput u xs
def values : List Nat := [1, 2, 3, 4]
example : byInput 2 values = 7 := by decide +kernel
