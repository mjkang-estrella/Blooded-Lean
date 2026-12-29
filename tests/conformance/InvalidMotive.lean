/-! The recursive result has a different type than the projected structure. The
constructors of both types have the same position and number of fields. -/
noncomputable section
inductive T where | a (n : Nat) | b (n : Nat)
structure Box where val : Nat
def M (n : Nat) : Type := Nat.rec (motive := fun _ => Type) T (fun _ _ => Box) n
def step (n : Nat) (ih : M n) : Box :=
  Nat.rec (motive := fun n => M n → Box)
    (fun (ih : T) => T.rec (motive := fun _ => Box) (fun _ => Box.mk 100) (fun _ => Box.mk 200) ih)
    (fun _ _ (ih : Box) => Box.mk ih.val) n ih
def G (x n : Nat) : Nat := (Nat.rec (motive := M) (T.b x) (fun n ih => step n ih) (Nat.succ n) : Box).val
theorem right (x : Nat) : G x 1 = 200 := rfl
theorem wrong : G 5 1 = 100 := by decide +kernel
