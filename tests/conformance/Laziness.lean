-- `huge` needs 2^64 steps. Every check here finishes only if it is never evaluated.
set_option linter.unusedVariables false
def spin : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => spin n (a + 1)
noncomputable def huge : Nat := spin (2^64) 0
noncomputable def hugeB : Bool := Nat.beq (spin (2^64) 1) 3
noncomputable def hugeL : List Nat := (List.range (2^64)).map (· + 1)
noncomputable def hugeP : Nat × Nat := (huge, 4)
noncomputable def hugeF : Nat → Nat := fun x => spin (2^64) x
def konst (a _b : Nat) : Nat := a
def third (_ _ c : Nat) : Nat := c
def pick : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _+1, _, b => b
def firstZero (f : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if f i = 0 then i else firstZero f n (i + 1)
structure Rec where
  a : Nat
  b : Nat
  c : Bool
  f : Nat → Nat
noncomputable def r : Rec := { a := 5, b := huge, c := hugeB, f := fun x => if x = 0 then 1 else huge }
def allNat (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && allNat p xs
def anyNat (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => p x || anyNat p xs
def lazyAcc : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n+1, a, b => lazyAcc n (a + 1) (b + b * b)
def takeL {α} : Nat → List α → List α
  | 0, _ => []
  | _+1, [] => []
  | n+1, x :: xs => x :: takeL n xs
def grid : Nat → List Nat → Nat
  | 0, _ => 0
  | n+1, xs => grid n (huge' :: xs) + 1
where huge' := spin (2^63) 7
-- Unused arguments.
example : konst 5 huge = 5 := by decide +kernel
example : ((fun _ => 5) huge) = 5 := by decide +kernel
example : third huge huge 6 = 6 := by decide +kernel
example : ((fun (_ : Bool) (x : Nat) => x + 1) hugeB 6) = 7 := by decide +kernel
example : Function.const Nat 5 huge = 5 := by decide +kernel
example : konst (konst 5 huge) (konst huge 5) = 5 := by decide +kernel
example : ((fun f : Nat → Nat => f 2) (fun x => konst x (hugeF x))) = 2 := by decide +kernel
example : (let h := huge; 5) = 5 := by decide +kernel
example : (let h := huge; let g := h + h; let k := fun x => x + h; konst 5 (k g)) = 5 := by decide +kernel
example : (have h := huge; 5) = 5 := by decide +kernel
example : lazyAcc 50 0 2 = 50 := by decide +kernel
example : lazyAcc 200 3 2 = 203 := by decide +kernel
example : grid 20 [] = 20 := by decide +kernel
-- Untaken branches.
example : (if 1 = 1 then 5 else huge) = 5 := by decide +kernel
example : (if 1 = 2 then huge else 6) = 6 := by decide +kernel
example : (if h : 1 = 2 then huge else 6) = 6 := by decide +kernel
example : cond true 5 huge = 5 := by decide +kernel
example : cond (Nat.beq 1 2) huge 6 = 6 := by decide +kernel
example : ((match 0 with | 0 => 5 | _+1 => huge)) = 5 := by decide +kernel
example : ((match 3 with | 0 => huge | n+1 => n)) = 2 := by decide +kernel
example : ((match [1, 2] with | [] => huge | [_] => huge | x :: _ => x)) = 1 := by decide +kernel
example : pick 0 5 huge = 5 := by decide +kernel
example : pick 1 huge 6 = 6 := by decide +kernel
example : (@Bool.rec (fun _ => Nat) huge 5 true) = 5 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun _ _ => huge) 0) = 5 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) huge (fun n _ => n) 6) = 5 := by decide +kernel
example : (@Nat.casesOn (fun _ => Nat) 7 huge (fun n => n)) = 6 := by decide +kernel
example : (some 5).getD huge = 5 := by decide +kernel
example : (none.getD 5 : Nat) = 5 := by decide +kernel
example : ((some huge).elim 5 (fun _ => 6)) = 6 := by decide +kernel
example : ((some 5 <|> some huge).getD huge) = 5 := by decide +kernel
example : ([1, 2, 3].headD huge) = 1 := by decide +kernel
example : ([1, huge, huge].headD 4) = 1 := by decide +kernel
example : [5, huge, 6].getD 2 huge = 6 := by decide +kernel
-- Short circuits.
example : ((false && hugeB)) = false := by decide +kernel
example : ((true || hugeB)) = true := by decide +kernel
example : ((Nat.ble 3 2 && hugeB)) = false := by decide +kernel
example : (decide (1 = 2 ∧ huge = 3)) = false := by decide +kernel
example : (decide (1 = 1 ∨ huge = 3)) = true := by decide +kernel
example : (decide (1 = 2 → huge = 3)) = true := by decide +kernel
example : (allNat (fun x => if x = 3 then false else if x = 4 then hugeB else true) [1, 2, 3, 4]) = false := by decide +kernel
example : (anyNat (fun x => if x = 3 then true else if x = 4 then hugeB else false) [1, 2, 3, 4]) = true := by decide +kernel
example : ([1, 2, 3, 4].all (fun x => if x = 3 then false else if x = 4 then hugeB else true)) = false := by decide +kernel
example : ([1, 2, 3, 4].any (fun x => if x = 3 then true else if x = 4 then hugeB else false)) = true := by decide +kernel
example : (decide (∃ x ∈ [2, 1, 3, 4], if x = 2 then True else huge = 1)) = true := by decide +kernel
example : (decide (∀ x ∈ [2, 1, 3], if x = 2 then False else huge = 1)) = false := by decide +kernel
-- Unused fields and components.
example : (5, huge).1 = 5 := by decide +kernel
example : (huge, 5).2 = 5 := by decide +kernel
example : hugeP.2 = 4 := by decide +kernel
example : (huge, (hugeB, 7)).2.2 = 7 := by decide +kernel
example : r.a = 5 := by decide +kernel
example : r.f 0 = 1 := by decide +kernel
example : ({ r with a := 8 }.a) = 8 := by decide +kernel
example : ({ r with b := 8 }.b + r.a) = 13 := by decide +kernel
example : ((match r with | ⟨a, _, _, _⟩ => a)) = 5 := by decide +kernel
example : ((fun p : Nat × Nat => (p.2, p.1)) (huge, 5) |>.1) = 5 := by decide +kernel
example : ((⟨5, by decide⟩ : { n : Nat // n < 10 ∨ n = 2^64 }).val) = 5 := by decide +kernel
example : [huge, huge, huge].length = 3 := by decide +kernel
example : [huge, 2, huge].tail.head! = 2 := by decide +kernel
example : ([huge, huge].map hugeF).length = 2 := by decide +kernel
example : ([(1, huge), (2, huge)].map Prod.fst).foldl (· + ·) 0 = 3 := by decide +kernel
example : (List.zip [1, 2, 3] [huge, huge, huge]).length = 3 := by decide +kernel
example : (List.replicate 30 huge).length = 30 := by decide +kernel
example : (([3, 4].foldl (fun p x => (p.1 + x, p.2 * huge)) (0, huge)).1) = 7 := by decide +kernel
example : (([3, 4].foldr (fun x p => (p.1 + x, p.2 * huge)) (0, huge)).1) = 7 := by decide +kernel
-- Literal fuel far larger than the number of steps used.
example : (firstZero (fun i => 10 - i) (2^64) 0) = 10 := by decide +kernel
example : (firstZero (fun i => 300 - i) (10^100) 0) = 300 := by decide +kernel
example : (@Nat.rec (fun _ => Nat → Nat) (fun _ => 0) (fun _ r i => if i * i > 1000 then i else r (i + 1)) (2^64) 0) = 32 := by decide +kernel
example : ((takeL 5 (@Nat.rec (fun _ => Nat → List Nat) (fun _ => []) (fun _ r i => i :: r (i + 2)) (2^70) 1)).foldl (· + ·) 0) = 25 := by decide +kernel
example : ((@Nat.rec (fun _ => Nat → List Nat) (fun _ => []) (fun _ r i => i :: r (i + 2)) (2^70) 1).headD 0) = 1 := by decide +kernel
example : ((@Nat.rec (fun _ => Nat → List Nat) (fun _ => []) (fun _ r i => i :: r (i + 2)) (2^70) 1)[20]!) = 41 := by decide +kernel
example : ((match (2^64 : Nat) with | 0 => huge | n+1 => n)) = 18446744073709551615 := by decide +kernel
example : Nat.ble 3 (2^64) = true := by decide +kernel
example : ((List.range 5).foldl (fun a x => if x < 4 then a + x else konst a huge) 0) = 6 := by decide +kernel
example : konst 5 huge = 5 := rfl
example : (5, huge).1 = 5 := rfl
example : cond true 5 huge = 5 := rfl
example : r.a = 5 := rfl
example : konst 5 huge = konst 5 (huge + 1) := by decide +kernel
example : (fun x : Nat => konst x huge) = fun x => x := rfl
