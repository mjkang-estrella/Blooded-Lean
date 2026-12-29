/-! Casts along equations between proofs. The kernel discards them, because all
proofs of a proposition agree. Matches on `rfl` contain such casts. -/
theorem equal : "a" = "a" := by decide +kernel
theorem different : "a" ≠ "b" := by decide +kernel
theorem member : "green" ∈ ["red", "green"] := by decide +kernel
theorem lookup : [("x", 1), ("y", 2)].lookup "y" = some 2 := by decide +kernel
def color : String → Nat | "red" => 1 | "green" => 2 | _ => 0
theorem literal : color "green" = 2 := by decide +kernel

def shift (a b : Nat) (h : a = b) : Fin (a + 1) → Nat := match a, b, h with | n, _, rfl => fun i => i.val + n
theorem shifted : shift 3 3 rfl 2 = 5 := by decide +kernel

structure Short where
  l : List Nat
  h : l.length < 10
def Short.eq : (a b : Short) → Decidable (a = b)
  | ⟨l, h⟩, ⟨m, i⟩ => if e : l = m then match l, m, e, h, i with | _, _, rfl, _, _ => isTrue rfl
    else isFalse (by intro c; injection c; contradiction)
theorem short : (match Short.eq ⟨[1, 2], by decide⟩ ⟨[1, 2], by decide⟩ with | isTrue _ => 1 | _ => 2) = 1 := by
  decide +kernel

axiom proofs : ∀ {P : Prop} (p q : P), p = q
axiom mixed : ∀ {P Q : Prop} (p : P) (q : Q), HEq p q
theorem opaqueProofs : (Eq.rec (motive := fun _ _ => Nat) 7 (proofs (proofs trivial trivial) rfl) : Nat) = 7 := by
  decide +kernel
theorem heterogeneous : (HEq.rec (motive := fun _ _ => Nat) 7 (mixed (Nat.le_succ 2) (Nat.le_succ_of_le (Nat.le_refl 2))) : Nat) = 7 := by
  decide +kernel

/-! Equal function types that mention variables. -/
theorem all (n m : Nat) : (Fin n → True) = (Fin m → True) :=
  propext ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem lets : (let n := 3; let m := 1 + 2
    let r : Nat := Eq.rec (motive := fun _ _ => Nat) 7 (all n m)
    r) = 7 := by decide +kernel
def inner (n : Nat) : Nat :=
  let r : Nat → Nat := fun k => Eq.rec (motive := fun _ _ => Nat) k (all n n)
  r 7
theorem inFunction : inner 3 = 7 := by decide +kernel
