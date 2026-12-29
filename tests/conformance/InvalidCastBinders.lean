/-! These casts change a type that mentions a variable only below a function
type. The two types differ, so the kernel does not reduce the casts. -/
theorem all (n m : Nat) : (Fin n → True) = (Fin m → True) :=
  propext ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem lets : (let n := 3; let m := 1
    let r : Nat := Eq.rec (motive := fun _ _ => Nat) 7 (all n m)
    r) = 7 := by decide +kernel

def parameters (n m : Nat) : Nat :=
  let r : Nat := Eq.rec (motive := fun _ _ => Nat) 7 (all n m)
  r
theorem arguments : parameters 3 1 = 7 := by decide +kernel

def loop (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let r : Nat := Eq.rec (motive := fun _ _ => Nat) 7 (all n m)
    r + loop m n
theorem inLoop : loop 1 2 = 14 := by decide +kernel

def inner (n m : Nat) : Nat :=
  let r : Nat → Nat := fun k => Eq.rec (motive := fun _ _ => Nat) k (all n m)
  r 7
theorem inFunction : inner 3 1 = 7 := by decide +kernel

theorem dependent : (let n := 3; let m := 1
    let r : Nat := Eq.rec (motive := fun _ _ => Nat) 7
      (propext ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩ : (∀ k : Nat, Fin (n + k) → True) = (∀ k : Nat, Fin (m + k) → True))
    r) = 7 := by decide +kernel

-- The proofs agree only if their types do.
axiom proofs : ∀ {P Q : Prop} (p : P) (q : Q), HEq p q
theorem propositions : (HEq.rec (motive := fun _ _ => Nat) 7 (proofs (rfl : 1 = 1) (rfl : 2 = 2)) : Nat) = 7 := by
  decide +kernel
