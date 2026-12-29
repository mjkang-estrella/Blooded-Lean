-- Quotients, equality transport and casts on closed data, K-like reduction with proofs that do not reduce.
set_option linter.unusedVariables false
def modS (n : Nat) : Setoid Nat := ⟨fun a b => a % n = b % n, ⟨fun _ => rfl, fun h => h.symm, fun h g => h.trans g⟩⟩
def ZM (n : Nat) := Quotient (modS n)
def ZM.mk (n a : Nat) : ZM n := Quotient.mk (modS n) a
def ZM.val {n : Nat} : ZM n → Nat := Quotient.lift (· % n) (fun _ _ h => h)
def ZM.add {n : Nat} : ZM n → ZM n → ZM n :=
  Quotient.lift₂ (s₁ := modS n) (s₂ := modS n) (fun a b => ZM.mk n (a + b)) (fun a b c d h g => Quotient.sound (s := modS n) (by
    show (a + b) % n = (c + d) % n
    have h : a % n = c % n := h
    have g : b % n = d % n := g
    rw [Nat.add_mod, h, g, ← Nat.add_mod]))
example : (ZM.mk 7 23).val = 2 := by decide +kernel
example : ((ZM.mk 7 23).add (ZM.mk 7 6)).val = 1 := by decide +kernel
example : (((List.range 20).foldl (fun a i => a.add (ZM.mk 11 (i * i))) (ZM.mk 11 0)).val) = 6 := by decide +kernel
def anyRel (α : Type) : α → α → Prop := fun _ _ => True
def Bag := Quot (List.Perm (α := Nat))
example : (Quot.lift (r := fun a b : Nat => a = b) (fun n => n * 2) (fun _ _ h => by rw [h]) (Quot.mk _ 21)) = 42 := by decide +kernel
example : (Quot.lift (r := fun a b : Nat => a = b) (fun n m => n * 2 + m) (fun _ _ h => by rw [h]) (Quot.mk _ 21) 100) = 142 := by decide +kernel
example : (Quot.lift (r := fun a b : Nat => a = b) (fun n m k => n * 2 + m - k) (fun _ _ h => by rw [h]) (Quot.mk _ 21) 100 1) = 141 := by decide +kernel
example : (Quot.lift (r := anyRel Nat) (fun _ => 3) (fun _ _ _ => rfl) (Quot.mk _ 21)) = 3 := by decide +kernel
example : (Quot.lift (r := anyRel Bool) (fun _ => true) (fun _ _ _ => rfl) (Quot.mk _ false)) = true := by decide +kernel
example : (Quot.liftOn (r := anyRel (Quot (anyRel Nat))) (Quot.mk _ (Quot.mk (anyRel Nat) 4)) (fun _ => 9) (fun _ _ _ => rfl)) = 9 := by decide +kernel
theorem ndrecConst {α : Type} {a b : α} (h : a = b) (n : Nat) : @Eq.ndrec α a (fun _ => Nat) n b h = n := by cases h; rfl
example : (@Quot.rec Nat (anyRel Nat) (fun _ => Nat) (fun _ => 3) (fun _ _ _ => ndrecConst _ _) (Quot.mk _ 21)) = 3 := by decide +kernel
example : (Quot.recOn (r := fun a b : Nat => a = b) (motive := fun _ => Nat) (Quot.mk _ 21) (fun n => n + 1) (fun _ _ h => by cases h; rfl)) = 22 := by decide +kernel
example : (Quot.lift (r := List.Perm) (List.foldr (· + ·) 0) (fun a b h => by induction h <;> simp_all; omega) (Quot.mk _ [4, 5, 6])) = 15 := by decide +kernel
example : ((Quotient.mk (modS 5) 13 |> Quotient.lift (s := modS 5) (fun a => (a % 5) * 10) (fun _ _ h => congrArg (· * 10) h))) = 30 := by decide +kernel
def liftFn : Quot (anyRel Nat) → Nat → Nat := Quot.lift (fun _ => fun k => k + 1) (fun _ _ _ => rfl)
example : liftFn (Quot.mk _ 7) 8 = 9 := by decide +kernel
example : ([Quot.mk _ 7, Quot.mk _ 8].foldl (fun a q => liftFn q a) 0) = 2 := by decide +kernel
example : (Quot.lift (fun _ : Nat => 6) (fun _ _ _ => rfl) (Squash.mk 5)) = 6 := by decide +kernel
-- cast, Eq.mp, Eq.mpr and ▸ by rfl.
example : cast rfl 5 = 5 := by decide +kernel
example : Eq.mp rfl 5 = 5 := by decide +kernel
example : Eq.mpr rfl 5 = 5 := by decide +kernel
example : (((rfl : 3 = 3) ▸ (2 : Fin 3) : Fin 3).val) = 2 := by decide +kernel
example : (cast (rfl : (Nat → Nat) = (Nat → Nat)) Nat.succ 5) = 6 := by decide +kernel
example : ((cast (rfl : Fin 5 = Fin (2 + 3)) 4).val) = 4 := by decide +kernel
example : ((cast (congrArg Fin (rfl : 2 + 3 = 5)) 4).val) = 4 := by decide +kernel
-- The same through theorems. K reduction needs only that both sides are definitionally equal.
theorem natNat : Nat = Nat := by have : True = True := propext Iff.rfl; exact rfl
theorem comm23 : 2 + 3 = 3 + 2 := Nat.add_comm 2 3
theorem pow10 : 2 ^ 10 = 1024 := by decide
theorem viaPropext : (∀ _ : Nat, True) = True := propext ⟨fun _ => trivial, fun _ _ => trivial⟩
theorem natViaPropext : (fun _ : Prop => Nat) (∀ _ : Nat, True) = (fun _ : Prop => Nat) True := congrArg (fun _ : Prop => Nat) viaPropext
theorem fnEq : (fun x : Nat => x + 0) = fun x => x := funext fun _ => rfl
axiom natAx : Nat = Nat
axiom fiveAx : 5 = 2 + 3
example : cast natNat 5 = 5 := by decide +kernel
example : cast natAx 5 = 5 := by decide +kernel
example : cast natAx (cast natAx 5 + cast natNat 6) = 11 := by decide +kernel
example : cast natViaPropext 8 = 8 := by decide +kernel
example : (cast (congrArg Fin comm23) (4 : Fin 5)).val = 4 := by decide +kernel
example : ((comm23 ▸ (4 : Fin (2 + 3)) : Fin (3 + 2)).val) = 4 := by decide +kernel
example : ((pow10 ▸ (1000 : Fin 1024) : Fin (2 ^ 10)).val) = 1000 := by decide +kernel
example : ((fiveAx ▸ (4 : Fin 5) : Fin (2 + 3)).val) = 4 := by decide +kernel
example : ((fiveAx ▸ fun i : Fin 5 => i.val * 2 : Fin (2 + 3) → Nat) 3) = 6 := by decide +kernel
example : (@Eq.rec Nat 5 (fun _ _ => Nat → Nat) (fun x => x * 3) (2 + 3) fiveAx 7) = 21 := by decide +kernel
example : (@Eq.rec Nat 5 (fun n _ => Fin n → Nat) (fun x => x.val * 3) (2 + 3) fiveAx 4) = 12 := by decide +kernel
example : (@Eq.rec (Nat → Nat) (fun x => x + 0) (fun _ _ => Nat) 12 (fun x => x) fnEq) = 12 := by decide +kernel
example : (@Eq.rec (Nat → Nat) (fun x => x + 0) (fun f _ => Fin (f 3) → Nat) (fun i => i.val) (fun x => x) fnEq 2) = 2 := by decide +kernel
example : (@Eq.rec Prop (∀ _ : Nat, True) (fun _ _ => Nat) 12 (∀ _ : Nat, True) rfl) = 12 := by decide +kernel
example : (Fin.cast comm23 4).val = 4 := by decide +kernel
example : ((Fin.castLE (by decide : 3 ≤ 9) 2).val) = 2 := by decide +kernel
example : (((5#8).cast (rfl : 8 = 4 + 4)).toNat) = 5 := by decide +kernel
example : (Fin.cast (Nat.succ_add 2 3) (5 : Fin 6)).val = 5 := by decide +kernel
example : (@HEq.rec Nat 5 (fun _ _ => Nat) 3 Nat (2 + 3) (heq_of_eq fiveAx)) = 3 := by decide +kernel
example : (@Eq.rec Nat 5 (fun _ _ => Nat) 3 5 (eq_of_heq (HEq.refl 5))) = 3 := by decide +kernel
example : (@id Nat (Eq.casesOn (motive := fun _ _ => Nat) fiveAx 77)) = 77 := by decide +kernel
example : ((Subtype.mk 5 comm23 : { n : Nat // 2 + 3 = 3 + 2 }).val) = 5 := by decide +kernel
-- Different functions, but the two types unfold to the same Fin 7, so the proof by funext is not inspected.
def G (f : Nat → Nat) : Type := Fin (f 0 + 7)
theorem zeroAdd : (fun x : Nat => 0 + x) = fun x => x := funext Nat.zero_add
example : ((cast (congrArg G zeroAdd) (3 : Fin 7) : G fun x => x).val) = 3 := by decide +kernel
example : (@Eq.rec (Nat → Nat) (fun x => 0 + x) (fun _ _ => Nat) 12 (fun x => 0 + (0 + x)) (funext fun x => (Nat.zero_add (0 + x)).symm) |> fun _ => 7) = 7 := by decide +kernel
-- User defined equality like families, with and without K.
inductive MyEq (a : Nat) : Nat → Prop where | refl : MyEq a a
set_option inductive.autoPromoteIndices false in
inductive MyEq2 : Nat → Nat → Prop where | refl (n : Nat) : MyEq2 n n
theorem my5 : MyEq 5 (3 + 2) := .refl
theorem my5' : MyEq2 5 (3 + 2) := .refl 5
axiom my5Ax : MyEq 5 (3 + 2)
example : (@MyEq.rec 5 (fun _ _ => Nat) 8 (3 + 2) my5) = 8 := by decide +kernel
example : (@MyEq.rec 5 (fun _ _ => Nat) 8 (3 + 2) my5Ax) = 8 := by decide +kernel
example : (@MyEq2.rec (fun _ _ _ => Nat) (fun n => n + 1) 5 (3 + 2) my5') = 6 := by decide +kernel
theorem andThm : 1 = 1 ∧ 2 = 1 + 1 := ⟨rfl, rfl⟩
example : (@And.rec (1 = 1) (2 = 1 + 1) (fun _ => Nat) (fun _ _ => 6) andThm) = 6 := by decide +kernel
example : (@And.casesOn (1 = 1) (2 = 1 + 1) (fun _ => Nat → Nat) andThm (fun _ _ x => x + 6) 1) = 7 := by decide +kernel
example : ((if h : 1 = 1 ∧ 2 = 2 then (match h with | ⟨_, _⟩ => 5) else 6)) = 5 := by decide +kernel
example : ((match (rfl : 3 = 3) with | rfl => 5)) = 5 := by decide +kernel
example : ((match 5, (rfl : 5 = 5) with | _, rfl => 5)) = 5 := by decide +kernel
example : ((match 7, comm23 with | x, _ => x)) = 7 := by decide +kernel
example : cast natNat 5 = 5 := rfl
example : (ZM.mk 7 23).val = 2 := rfl
example : (cast (congrArg Fin comm23) (4 : Fin 5)).val = 4 := rfl
example : (ZM.mk 7 23).val = 2 := by decide
