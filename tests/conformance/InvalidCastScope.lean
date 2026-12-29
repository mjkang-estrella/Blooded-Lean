-- A cast that was checked in one place says nothing about other places.
abbrev cast' {x y : Nat} (h : x = y) (n : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) n h
axiom bad : 3 = 4
def either (b : Bool) (x y : Nat) (h : x = y) : Nat := if b then cast' h 1 else cast' h 2
theorem left : either true 3 4 bad = 1 := by decide +kernel
theorem right : either false 3 4 bad = 2 := by decide +kernel
-- The first cast is never evaluated.
def lazy (n x y : Nat) (h : x = y) : Nat :=
  let p := cast' h n
  if n = 0 then p else cast' h 2
theorem suspended : lazy 1 3 4 bad = 2 := by decide +kernel
def component (x y : Nat) (h : x = y) : Nat := (cast' h 1, cast' h 5).2
theorem pair : component 3 4 bad = 5 := by decide +kernel
-- The equation of the first cast holds, the one of the second does not.
def mixed (x y z : Nat) (h : x = y) (i : x = z) : Nat := cast' h (cast' i 7)
theorem second : mixed 3 3 4 rfl bad = 7 := by decide +kernel
def swapped (x y z : Nat) (h : x = y) (i : x = z) : Nat := cast' i (cast' h 7)
theorem first : swapped 3 3 4 rfl bad = 7 := by decide +kernel
-- The equation holds for the outer variables only.
def inner (x y : Nat) (h : x = y) (i : ∀ n, x + n = y + n * n) : Nat → Nat
  | 0 => cast' h 1
  | n + 1 => cast' h (cast' (i n) (inner x y h i n))
axiom worse : ∀ n, 3 + n = 3 + n * n
theorem loop : inner 3 3 rfl worse 2 = 1 := by decide +kernel
theorem loop' : inner 3 3 rfl worse 3 = 1 := by decide +kernel
