/-! Casts between terms that differ only in types or propositions, which the
machine does not represent. The equalities need an axiom, so Lean is stuck. -/

namespace SharedField
structure S where
  α : Prop
  β : Prop
  h : α = β
  k : Nat
abbrev cast5 (s : S) : Nat :=
  S.rec (motive := fun _ => Nat) (fun α β h k => @Eq.rec Prop α (fun _ _ => Nat) k β h) s
abbrev mk (n : Nat) (h : (n = n) = (n = n ∧ True)) : Nat :=
  let s := S.mk (n = n) (n = n ∧ True) h n
  cast5 s + cast5 s + s.k
theorem pe (n : Nat) : (n = n) = (n = n ∧ True) := propext ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
noncomputable def t (n : Nat) : Nat := mk (n+1) (pe (n+1))
theorem good : t 4 = 15 := by decide +kernel
end SharedField

namespace Match
-- natural style: a pattern match on a shared structure of propositions
structure S where
  α : Prop
  β : Prop
  h : α = β
  k : Nat
noncomputable def g (n : Nat) (h : (n = n) = (n = n ∧ True)) : Nat :=
  let s := S.mk (n = n) (n = n ∧ True) h n
  match s with
  | ⟨α, β, h, k⟩ => (@Eq.rec Prop α (fun _ _ => Nat) k β h) + s.k
theorem good : g 4 (propext ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) = 8 := by decide +kernel
end Match

namespace Remembered
structure S where
  p : Prop
  k : Nat
noncomputable def mkS (p : Prop) (n : Nat) : S :=
  Nat.rec (motive := fun _ => S) ⟨p, 0⟩ (fun _ ih => ⟨p, ih.k + 1⟩) n
theorem e (n : Nat) : mkS (n = n) 3 = mkS (n = n ∧ True) 3 := by
  rw [show (n = n ∧ True) = (n = n) from propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩]
noncomputable def t (n : Nat) : Nat :=
  @Eq.rec S (mkS (n = n) 3) (fun _ _ => Nat) 7 (mkS (n = n ∧ True) 3) (e n)
theorem good : t 4 = 7 := by decide +kernel
end Remembered

namespace RememberedFunction
structure S where
  p : Prop
noncomputable def g (p : Prop) : Nat → S
 | 0 => ⟨p⟩
 | n+1 => g p n
theorem h : g (True ∧ False) 3 = g (False ∧ True) 3 := congrArg (g · 3) (propext And.comm)
noncomputable def c : Nat := @Eq.rec S (g (True ∧ False) 3) (fun _ _ => 7 = 7 → Nat) (fun _ => 7) (g (False ∧ True) 3) h rfl
example : c = 7 := by decide +kernel
example : c = 7 := by decide +kernel
end RememberedFunction

namespace Repeated
structure S where
  p : Prop
  n : Nat
noncomputable def g (p : Prop) : Nat → S
 | 0 => ⟨p, 5⟩
 | n+1 => g p n
theorem e (p q : Prop) : g (p ∧ q) 3 = g (q ∧ p) 3 := congrArg (g · 3) (propext And.comm)
noncomputable def c (p q : Prop) : Nat := @Eq.rec S (g (p ∧ q) 3) (fun _ _ => Nat) 7 (g (q ∧ p) 3) (e p q)
example : g True 3 = g (True ∧ True) 3 → True := fun _ => trivial
example : (g (True ∧ True) 3).n + (g (True ∧ True) 3).n  = 10 := by decide +kernel
example : c True False = 7 := by decide +kernel
example : c False True = 7 := by decide +kernel
example : c True False + c False True + c True True = 21 := by decide +kernel
end Repeated

namespace TwoFields
structure S where
  p : Prop
  n : Nat
-- both sides are erased fields of shared constructor applications
noncomputable def c (P Q : Prop) (h : P = Q) : Nat :=
  (fun (s t : S) (h : s.1 = t.1) =>
    @S.rec (fun s => s.1 = t.1 → Nat) (fun p n =>
      @S.rec (fun t => p = t.1 → Nat) (fun q m h => @Eq.rec Prop p (fun _ _ => Nat) (n + m) q h) t) s h + s.2 + t.2)
   (S.mk P 1) (S.mk Q 2) h
theorem e (P Q : Prop) : (P ∧ Q) = (Q ∧ P) := propext And.comm
example : c (True ∧ False) (False ∧ True) (e _ _) = 6 := by decide +kernel
end TwoFields

namespace Types
inductive Single where | z
inductive Four where | a | b | c | d
structure Aa where
  x : Four
  y : Single
structure Bb where
  x : Bool
  y : Bool
structure Box where
  α : Type
  val : α
/-- Consistent: both types have four elements. -/
axiom ax : Aa = Bb
noncomputable def second (b : Bb) : Nat := @Bb.rec (fun _ => Nat) (fun _ y => @Bool.rec (fun _ => Nat) 0 1 y) b
noncomputable def g (v : Aa) (w : Bb) : Nat :=
  let s : Box := ⟨Aa, v⟩
  let t : Box := ⟨Bb, w⟩
  Nat.add (second (@Box.rec (fun s' => s'.α = Bb → Bb)
    (fun α x => @Box.rec (fun t' => α = t'.α → t'.α) (fun β _ h => @Eq.rec Type α (fun γ _ => γ) x β h) t) s ax))
   (Nat.mul 0 (Nat.add (@Box.rec (fun _ => Nat) (fun _ _ => 0) s) (@Box.rec (fun _ => Nat) (fun _ _ => 0) t)))
theorem g_eq (v : Aa) (w : Bb) : g v w = second (cast ax v) + 0 *  0 := rfl
theorem ga : g ⟨.a, .z⟩ ⟨true, true⟩ = 0 := by decide +kernel
theorem gb : g ⟨.b, .z⟩ ⟨true, true⟩ = 0 := by decide +kernel
theorem gc : g ⟨.c, .z⟩ ⟨true, true⟩ = 0 := by decide +kernel
theorem gd : g ⟨.d, .z⟩ ⟨true, true⟩ = 0 := by decide +kernel
theorem all (v : Aa) : second (cast ax v) = 0 := by
  have h := g_eq v ⟨true, true⟩
  rw [Nat.mul_zero, Nat.add_zero] at h
  rw [← h]
  match v with
  | ⟨.a, .z⟩ => exact ga
  | ⟨.b, .z⟩ => exact gb
  | ⟨.c, .z⟩ => exact gc
  | ⟨.d, .z⟩ => exact gd
theorem contradiction : False := by
  have h := all (cast ax.symm ⟨true, true⟩)
  rw [cast_cast, cast_eq] at h
  exact absurd h (by decide)
#print axioms contradiction
end Types
