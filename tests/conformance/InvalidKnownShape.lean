/-! A closure that evaluates a variable learns its constructor. Code outside of
the closure must not use that, because there the variable can be stuck. -/

inductive W where | mk (n : Nat) (cs : List W) -- no eta for this type
instance : Inhabited W := ⟨.mk 0 []⟩
opaque w0 : W
noncomputable abbrev five (w : W) : Nat :=
  W.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (fun _ _ _ => 5) 0 (fun _ _ _ _ => 0) w
theorem h (w : W) : five w = 5 := by cases w; rfl
def second (_ : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n
noncomputable def p (q : W) : Nat :=
  let v : Nat := five q
  second (fun n => (Eq.rec (motive := fun _ _ => Nat) (Nat.add n v) (h q) : Nat)) v
theorem unevaluated : p w0 = 5 := by decide +kernel
theorem evaluated : p (.mk 0 []) = 5 := by decide +kernel

abbrev wc (w : W) (k : Nat) : Nat := match w with | .mk _ _ => k
theorem hc (w : W) (k : Nat) : wc w k = k := by cases w; rfl
def two (f g : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (g 0) (fun _ ih => ih + f n) n
def r (q : W) (m : Nat) : Nat :=
  let v : Nat := wc q (m + 1)
  two (fun n => (Eq.rec (motive := fun _ _ => Nat) (Nat.add n v) (hc q 5) : Nat)) (fun n => Nat.add n v) m
theorem sibling : r w0 0 = 1 := by decide +kernel
theorem sibling' : r (.mk 0 []) 0 = 1 := by decide +kernel
