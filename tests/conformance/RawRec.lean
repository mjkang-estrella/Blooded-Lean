-- Recursors applied directly, with unusual motives, extra arguments and partial application.
set_option linter.unusedVariables false
example : (@Nat.rec (fun _ => Nat) 5 (fun i r => i + 2 * r) 6) = 377 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun i _ => i) 6) = 5 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun _ r => r) 6) = 5 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun _ _ => 3) 0) = 5 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun _ _ => 3) (Nat.succ Nat.zero)) = 3 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 0 Nat.add 10) = 45 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 1 (fun i => Nat.mul (i + 1)) 10) = 3628800 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 7 (fun _ => Nat.succ) 10) = 17 := by decide +kernel
example : (@Nat.rec (fun _ => Nat → Nat) (fun x => x) (fun i r x => r (x + i)) 5 100) = 110 := by decide +kernel
example : (@Nat.rec (fun _ => Nat → Nat → Nat) (fun a b => a * 10 + b) (fun _ r a b => r b (a + b)) 5 0 1) = 58 := by decide +kernel
example : (@Nat.rec (fun _ => Nat → Nat → Nat → Nat) (fun a _ _ => a) (fun _ r a b c => r c a b) 4 1 2 3) = 3 := by decide +kernel
example : (@Nat.rec (fun _ => Nat × Nat) (0, 1) (fun _ p => (p.2, p.1 + p.2)) 30 |>.1) = 832040 := by decide +kernel
example : ((@Nat.rec (fun _ => Nat → Nat) (fun x => x) (fun i r x => r (x + i)) 5 ∘ Nat.succ) 100) = 111 := by decide +kernel
example : (@id Nat (@Nat.rec (fun n => Nat.rec Nat (fun _ _ => Nat → Nat) n) (4 : Nat) (fun i _ x => i * 100 + x) 0)) = 4 := by decide +kernel
example : (@Nat.rec (fun n => Nat.rec Nat (fun _ _ => Nat → Nat) n) (4 : Nat) (fun i _ x => i * 100 + x) 3 9) = 209 := by decide +kernel
-- Motive computing the arity of a function type.
def Arrows : Nat → Type | 0 => Nat | n+1 => Nat → Arrows n
def sumN : (n : Nat) → Nat → Arrows n := fun n => @Nat.rec (fun n => Nat → Arrows n) (fun a => a) (fun _ r a x => r (a + x)) n
example : @id Nat (sumN 0 5) = 5 := by decide +kernel
example : @id Nat (sumN 1 5 6) = 11 := by decide +kernel
example : @id Nat (sumN 4 5 6 7 8 9) = 35 := by decide +kernel
example : (@Nat.rec (fun n => Fin (n + 1) → Nat) (fun i => i.val) (fun n r i => if h : i.val < n + 1 then r ⟨i.val, h⟩ + 1 else 50) 5 3) = 52 := by decide +kernel
example : (@Nat.rec (fun n => Fin (n + 1) → Nat) (fun i => i.val) (fun n r i => if h : i.val < n + 1 then r ⟨i.val, h⟩ + 1 else 50) 5 5) = 50 := by decide +kernel
-- casesOn, recOn, and the literal/successor boundary.
example : (@Nat.casesOn (fun _ => Nat) 0 3 (fun n => n)) = 3 := by decide +kernel
example : (@Nat.casesOn (fun _ => Nat) 18446744073709551616 3 (fun n => n)) = 18446744073709551615 := by decide +kernel
example : (@Nat.casesOn (fun _ => Nat) (2^3000) 3 (fun n => n % 1000)) = 375 := by decide +kernel
example : (@Nat.casesOn (fun _ => Nat → Nat) 4 (fun x => x) (fun n x => n * x) 10) = 30 := by decide +kernel
example : (@Nat.recOn (fun _ => Nat) 4 10 (fun n r => n + r)) = 16 := by decide +kernel
example : (@Nat.casesOn (fun _ => Nat) (Nat.succ (5 - 9)) 3 (fun n => n + 70)) = 70 := by decide +kernel
example : (@Nat.casesOn (fun _ => Nat) (Nat.sub 5 9) 3 (fun n => n + 70)) = 3 := by decide +kernel
example : (@Nat.casesOn (fun _ => Bool) (Nat.gcd 0 0) true (fun _ => false)) = true := by decide +kernel
example : (@Nat.rec (fun _ => Nat) Nat.zero (fun _ r => Nat.succ (Nat.succ r)) 21) = 42 := by decide +kernel
example : (@Nat.rec (fun _ => Bool) false (fun _ r => !r) 1001) = true := by decide +kernel
example : (@Nat.casesOn (fun _ => Nat) (@Nat.casesOn (fun _ => Nat) 5 0 Nat.succ) 0 (fun n => n)) = 4 := by decide +kernel
-- Lists.
def l : List Nat := [4, 7, 1, 9]
example : (@List.rec Nat (fun _ => Nat) 1 (fun x _ r => x + 10 * r) l) = 19174 := by decide +kernel
example : (@List.rec Nat (fun _ => Nat) 1 (fun _ xs r => xs.length + 10 * r) l) = 10123 := by decide +kernel
example : (@List.rec Nat (fun _ => Nat → Nat) (fun a => a) (fun x _ r a => r (10 * a + x)) l 0) = 4719 := by decide +kernel
example : (@List.rec Nat (fun _ => Nat → Nat → Nat) (fun a b => a - b) (fun x _ r a b => r (b + x) a) l 100 3) = 108 := by decide +kernel
example : (@List.rec Nat (fun xs => Fin (xs.length + 1) → Nat) (fun _ => 77) (fun x _ r i => match i with | ⟨0, _⟩ => x | ⟨j+1, h⟩ => r ⟨j, Nat.lt_of_succ_lt_succ h⟩) l ⟨2, by decide⟩) = 1 := by decide +kernel
example : (@List.rec Nat (fun xs => Fin (xs.length + 1) → Nat) (fun _ => 77) (fun x _ r i => match i with | ⟨0, _⟩ => x | ⟨j+1, h⟩ => r ⟨j, Nat.lt_of_succ_lt_succ h⟩) l ⟨4, by decide⟩) = 77 := by decide +kernel
example : (@List.casesOn Nat (fun _ => Nat) l 0 (fun x xs => x * 100 + xs.length)) = 403 := by decide +kernel
example : (@List.casesOn Nat (fun _ => Nat → Nat) [] (fun y => y + 1) (fun x _ y => x * y) 6) = 7 := by decide +kernel
example : (@List.recOn Nat (fun _ => Nat) l 2 (fun x _ r => x * r)) = 504 := by decide +kernel
-- brecOn and below.
example : (@Nat.brecOn (fun _ => Nat) 10 (fun n f => match n, f with | 0, _ => 0 | 1, _ => 1 | _+2, f => f.1 + f.2.1)) = 55 := by decide +kernel
example : (@Nat.brecOn (fun _ => Nat → Nat) 6 (fun n f => match n, f with | 0, _ => fun x => x | _+1, f => fun x => f.1 (x + 1) + 1) 5) = 17 := by decide +kernel
example : (@List.brecOn Nat (fun _ => Nat) l (fun xs f => match xs, f with | [], _ => 1 | [x], _ => x | x :: _ :: _, f => x + 100 * f.1)) = 9010704 := by decide +kernel
-- Other core types.
example : (@Bool.rec (fun _ => Nat) 1 2 false) = 1 := by decide +kernel
example : (@Bool.rec (fun _ => Nat) 1 2 true) = 2 := by decide +kernel
example : (@Bool.rec (fun b => cond b Nat (Nat → Nat)) (fun x : Nat => x + 1) (2 : Nat) false 8) = 9 := by decide +kernel
example : (@Option.rec Nat (fun _ => Nat) 1 (fun x => x + 2) (some 5)) = 7 := by decide +kernel
example : (@Option.rec Nat (fun _ => Nat) 1 (fun x => x + 2) none) = 1 := by decide +kernel
example : (@Prod.rec Nat Nat (fun _ => Nat) (fun a b => a - b) (9, 4)) = 5 := by decide +kernel
example : (@Prod.rec Nat Nat (fun _ => Nat → Nat) (fun a b c => a * c + b) (9, 4) 10) = 94 := by decide +kernel
example : (@Sum.rec Nat Bool (fun _ => Nat) (fun a => a) (fun b => cond b 5 6) (.inr false)) = 6 := by decide +kernel
example : (@Sum.casesOn Nat Bool (fun _ => Nat) (.inl 3) (fun a => a) (fun b => cond b 5 6)) = 3 := by decide +kernel
example : (@Sigma.rec Nat (fun n => Fin (n + 1)) (fun _ => Nat) (fun a b => a * 10 + b.val) ⟨5, 2⟩) = 52 := by decide +kernel
example : (@Fin.rec 5 (fun _ => Nat) (fun v _ => v * v) 4) = 16 := by decide +kernel
example : (@Subtype.rec Nat (fun n => n < 5) (fun _ => Nat) (fun v _ => v + 1) ⟨3, by decide⟩) = 4 := by decide +kernel
example : (@PUnit.rec.{1, 1} (fun _ => Nat) 8 PUnit.unit) = 8 := by decide +kernel
example : (@And.rec (1 = 1) (2 = 2) (fun _ => Nat) (fun _ _ => 6) ⟨rfl, rfl⟩) = 6 := by decide +kernel
example : (@True.rec (fun _ => Nat) 12 trivial) = 12 := by decide +kernel
example : (@Decidable.rec (1 = 1) (fun _ => Nat) (fun _ => 0) (fun _ => 1) (instDecidableEqNat 1 1)) = 1 := by decide +kernel
example : (@Decidable.casesOn (1 = 2) (fun _ => Nat) (instDecidableEqNat 1 2) (fun _ => 0) (fun _ => 1)) = 0 := by decide +kernel
-- K-like recursors.
example : (@Eq.rec Nat 3 (fun _ _ => Nat) 9 3 rfl) = 9 := by decide +kernel
example : (@Eq.rec Nat 4 (fun n _ => Nat → Nat) (fun x => x * 2) (2 + 2) rfl 21) = 42 := by decide +kernel
example : (@HEq.rec Nat 3 (fun _ _ => Nat) 9 Nat 3 HEq.rfl) = 9 := by decide +kernel
example : (@Eq.ndrec Nat 3 (fun _ => Nat) 9 3 rfl) = 9 := by decide +kernel
example : (@Eq.recOn Nat 3 (fun _ _ => Nat) 3 rfl 9) = 9 := by decide +kernel
-- Partially applied recursors as function values.
def foldN : (Nat → Nat → Nat) → Nat → Nat := @Nat.rec (fun _ => Nat) 1
def addR (m : Nat) : Nat → Nat := Nat.rec m (fun _ => Nat.succ)
def mulR (m : Nat) : Nat → Nat := Nat.rec 0 (fun _ => addR m)
def powR (m : Nat) : Nat → Nat := Nat.rec 1 (fun _ => mulR m)
example : (foldN (fun i r => i + r) 5) = 11 := by decide +kernel
example : addR 3 4 = 7 := by decide +kernel
example : mulR 6 7 = 42 := by decide +kernel
example : powR 2 9 = 512 := by decide +kernel
example : ((l.map (addR 3)).foldl (fun a x => 100 * a + x) 0) = 7100412 := by decide +kernel
example : ((l.map (@Nat.rec (fun _ => Nat) 1 (fun _ r => 2 * r))).foldl (fun a x => 1000 * a + x) 0) = 16128002512 := by decide +kernel
example : ((List.zipWith (@Nat.rec (fun _ => Nat → Nat) id (fun _ r x => r (x + 2))) l l).foldl (fun a x => 100 * a + x) 0) = 12210327 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun i r => i + 2 * r) 4) = 91 := rfl
example : (@List.rec Nat (fun _ => Nat) 1 (fun x _ r => x + 10 * r) l) = 19174 := rfl
example : powR 2 3 = 8 := rfl
example : @id Nat (sumN 2 5 6 7) = 18 := rfl
example : mulR 3 4 = 12 := by decide
example : (@Bool.rec (fun _ => Nat) 1 2 true) = 2 := by decide
