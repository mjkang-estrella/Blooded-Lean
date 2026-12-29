/-! Casts whose sides are equal, but not by the conversion rules of the kernel.
Earlier versions dropped some of them. -/

-- `Nat.div` recurses on its first argument only after a look at the second.
opaque y : Nat
theorem zeroDiv : (Eq.rec (motive := fun _ _ => Nat) 7 (Nat.zero_div y) : Nat) = 7 := by decide +kernel
theorem zeroMod : (Eq.rec (motive := fun _ _ => Nat) 7 (Nat.zero_mod y) : Nat) = 7 := by decide +kernel

-- Two functions of an opaque proof. The first computes with it.
opaque h : True ∧ True := ⟨trivial, trivial⟩
def g (p : True ∧ True) : Nat := And.rec (fun _ _ => 5) p
opaque e1 : g h + 1 = g ⟨h.1, h.2⟩ + 1 := congrArg (g · + 1) (rfl : h = ⟨h.1, h.2⟩)
theorem offset : @Eq.rec Nat (g h + 1) (fun _ _ => Nat) 7 (g ⟨h.1, h.2⟩ + 1) e1 = 7 := by decide +kernel
abbrev k (p : True ∧ True) : Nat := And.rec (fun _ _ => 5) p + (0 * (1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1))
theorem e2 : k h = k ⟨h.1, h.2⟩ := congrArg k (rfl : h = ⟨h.1, h.2⟩)
theorem abbreviation : @Eq.rec Nat (k h) (fun _ _ => Nat) 7 (k ⟨h.1, h.2⟩) e2 = 7 := by decide +kernel
