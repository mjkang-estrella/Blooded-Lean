-- The cost of deciding whether a cast can be discarded.
abbrev cast' {x y : Nat} (h : x = y) (n : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) n h

-- Lean compares the arguments of the index function and does not compute it.
def slow : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => slow n ((acc * 3 + 1) % 1000003)
theorem same (a b c : Nat) (h : a + b = c) : BitVec (slow ((a + b) * 100000000000) 0) = BitVec (slow (c * 100000000000) 0) := by rw [h]
opaque five : 2 + 3 = 5 := rfl
def index (a b c : Nat) (h : a + b = c) (x : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) x (same a b c h)
example : index 2 3 5 five 7 = 7 := by decide +kernel

-- The dividend is stuck, and Lean never reaches the modulus.
opaque secret : Nat
example : (secret * 3) % slow 300000000000 0 = (secret * 3) % slow (3 * 100000000000) 0 := rfl

-- The same two lists over and over.
abbrev recast {xs ys : List Nat} (h : xs.map (· + 1) = ys) (n : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) n h
def go (xs ys : List Nat) (h : xs.map (· + 1) = ys) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => go xs ys h n (recast h (recast h (recast h (recast h (acc + n)))))
theorem lists : (List.range 600).map (· + 1) = (List.range 600).map Nat.succ := by simp
example : go (List.range 600) ((List.range 600).map Nat.succ) lists 3000 0 = 4498500 := by decide +kernel

-- An equation between variables, checked in every branch that needs it.
def branches (b : Bool) (x y : Nat) (h : x = y) (n : Nat) : Nat :=
  if b then cast' h (n + 1) + cast' h x else cast' h (cast' h (n + 2)) * cast' h y
example : (branches true 3 3 rfl 4, branches false 3 3 rfl 4) = (8, 18) := by decide +kernel
