/-! Casts under closures that learn the shape of a pair. -/
noncomputable def f (p : Nat × Nat) (l : List Nat) : Nat :=
  let y := Nat.add (Nat.mul p.1 7) p.2
  let k := fun (a z : Nat) =>
    @Eq.rec Nat (Prod.rec (motive := fun _ => Nat) (fun a b => Nat.add a b) p) (fun _ _ => Nat) (Nat.add a (Nat.mul y z)) (Nat.add p.1 p.2) rfl
  l.foldl k 0
noncomputable def f' (p : Nat × Nat) (l : List Nat) : Nat :=
  let k := fun (a z : Nat) =>
    @Eq.rec Nat (Prod.rec (motive := fun _ => Nat) (fun a b => Nat.add a b) p) (fun _ _ => Nat) (Nat.add a (Nat.mul (Nat.add (Nat.mul p.1 7) p.2) z)) (Nat.add p.1 p.2) rfl
  l.foldl k 0
example : f' (2, 3) (List.range 2000) = 17 * 1999000 := by decide +kernel
example : f (2, 3) (List.range 2000) = 17 * 1999000 := by decide +kernel

-- The shared value uses a field of the pair as well.
axiom ax (q : Nat × Nat) : (match q with | (a, b) => a + b) = q.1 + q.2
def snd (_ : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n
def p (q : Nat × Nat) : Nat :=
  let v : Nat := q.1 + q.2
  snd (fun n => (Eq.rec (motive := fun _ _ => Nat) (Nat.add n v) (ax q) : Nat)) v
theorem B : p (2, 3) = 5 := by decide +kernel
