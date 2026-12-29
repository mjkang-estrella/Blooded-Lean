-- Decidable instances: connectives, bounded quantifiers, lists, dependent if, user instances.
set_option linter.unusedVariables false
example : (decide (1 < 2 ∧ 2 < 3)) = true := by decide +kernel
example : (decide (1 < 2 ∧ 3 < 3)) = false := by decide +kernel
example : (decide (4 < 2 ∨ 2 < 3)) = true := by decide +kernel
example : (decide (4 < 2 ∨ 3 < 3)) = false := by decide +kernel
example : (decide (¬ 4 < 2)) = true := by decide +kernel
example : (decide (¬¬ 4 < 2)) = false := by decide +kernel
example : (decide (4 < 2 ↔ 3 < 3)) = true := by decide +kernel
example : (decide (4 < 5 ↔ 3 < 3)) = false := by decide +kernel
example : (decide (4 < 2 → 3 < 3)) = true := by decide +kernel
example : (decide (4 < 5 → 3 < 3)) = false := by decide +kernel
example : (decide (True ∧ ¬ False)) = true := by decide +kernel
example : (decide (¬ (1 = 1 ↔ 1 = 2))) = true := by decide +kernel
example : (decide (1 = 1 ∧ (2 = 3 ∨ ¬ (4 = 5 ∧ 6 = 6)) → 7 ≠ 7)) = false := by decide +kernel
example : (decide (∀ x < 20, x * x < 400)) = true := by decide +kernel
example : (decide (∀ x < 20, x * x < 361)) = false := by decide +kernel
example : (decide (∀ x, x < 10 → ∀ y, y < 10 → x + y = y + x)) = true := by decide +kernel
example : (decide (∀ x, x < 10 → ∀ y, y < x → x - y ≠ 0)) = true := by decide +kernel
example : (decide (∀ x, x ≤ 10 → x * x ≤ 100)) = true := by decide +kernel
example : (decide (∃ x, x < 20 ∧ x * x = 169)) = true := by decide +kernel
example : (decide (∃ x, x < 20 ∧ x * x = 170)) = false := by decide +kernel
example : (decide (∃ x ≤ 13, x * x = 169)) = true := by decide +kernel
example : (decide (∀ i : Fin 12, i.val * i.val ≤ 121)) = true := by decide +kernel
example : (decide (∀ i : Fin 12, i.val * i.val ≤ 120)) = false := by decide +kernel
example : (decide (∀ i j : Fin 6, i + j = j + i)) = true := by decide +kernel
example : (decide (∀ i : Fin 6, ∃ j : Fin 6, i + j = 0)) = true := by decide +kernel
example : (decide (∃ i : Fin 9, i * i = 7)) = true := by decide +kernel
example : (decide (∃ i : Fin 9, i * i = 5)) = false := by decide +kernel
example : (decide (∀ i : Fin 0, i.val = 5)) = true := by decide +kernel
example : (decide (∃ i : Fin 0, i.val = i.val)) = false := by decide +kernel
example : (decide (∀ b : Bool, b || !b)) = true := by decide +kernel
example : (decide (∀ b c : Bool, (b && c) = (c && b))) = true := by decide +kernel
example : (decide (∀ b : Bool, b = true)) = false := by decide +kernel
example : (decide (∃ b : Bool, b = false)) = true := by decide +kernel
example : (decide (∀ x ∈ [3, 5, 7], x % 2 = 1)) = true := by decide +kernel
example : (decide (∀ x ∈ [3, 5, 8], x % 2 = 1)) = false := by decide +kernel
example : (decide (∃ x ∈ [3, 5, 8], x % 2 = 0)) = true := by decide +kernel
example : (decide (∀ x ∈ ([] : List Nat), x < x)) = true := by decide +kernel
example : decide (5 ∈ [3, 5, 8]) = true := by decide +kernel
example : decide (6 ∈ [3, 5, 8]) = false := by decide +kernel
example : decide (6 ∉ [3, 5, 8]) = true := by decide +kernel
example : (decide ([1, 2, 3] = [1, 2, 3])) = true := by decide +kernel
example : (decide ([1, 2, 3] = [1, 2])) = false := by decide +kernel
example : decide ([1, 2, 3] ≠ [1, 3, 2]) = true := by decide +kernel
example : (decide ([1, 2] < [1, 3])) = true := by decide +kernel
example : (decide ([[1], [2, 3]] = [[1], [2, 3]])) = true := by decide +kernel
example : (decide (((1, true), some 3) = ((1, true), some 3))) = true := by decide +kernel
example : (decide (((1, true), some 3) = ((1, true), none))) = false := by decide +kernel
example : (decide ([1, 2, 3].Pairwise (· < ·))) = true := by decide +kernel
example : (decide ([1, 3, 2].Pairwise (· < ·))) = false := by decide +kernel
example : decide ([1, 3, 2].Nodup) = true := by decide +kernel
example : decide (2 ∣ 10) = true := by decide +kernel
example : decide (3 ∣ 10) = false := by decide +kernel
example : decide (0 ∣ 0) = true := by decide +kernel
example : decide (2^64 ∣ 2^100) = true := by decide +kernel
example : decide (Nat.Coprime 8 9) = true := by decide +kernel
example : ((if 3 = 3 ∧ 4 = 5 then 1 else if 3 = 3 ∨ 4 = 5 then 2 else 3)) = 2 := by decide +kernel
example : ((if h : 3 < 5 then (⟨3, h⟩ : Fin 5).val else 100)) = 3 := by decide +kernel
example : ((if h : 5 < 5 then (⟨5, h⟩ : Fin 5).val else 100)) = 100 := by decide +kernel
example : ((dite (2 = 3) (fun _ => 1) (fun h => if 2 = 2 then 5 else 6))) = 5 := by decide +kernel
example : ((if [1, 2].length = 2 then 7 else 8)) = 7 := by decide +kernel
example : ((if (3 == 4) = true then 7 else 8)) = 8 := by decide +kernel
example : ((if 3 == 4 then 7 else 8)) = 8 := by decide +kernel
example : ((bif 3 == 4 then 7 else 8)) = 8 := by decide +kernel
example : ((if ∀ x < 5, x < 4 then 7 else 8)) = 8 := by decide +kernel
example : (([1, 2, 3, 4, 5, 6].filter (fun x => x % 2 = 0 ∧ x > 2)).length) = 2 := by decide +kernel
example : (((List.range 60).filter (fun n => 2 ≤ n ∧ ∀ d < n, d ∣ n → d ≤ 1)).foldl (· + ·) 0) = 440 := by decide +kernel
-- User written instances, including one with a misleading unfolding path.
def Even (n : Nat) : Prop := ∃ k, n = 2 * k
instance decEven : DecidablePred Even := fun n =>
  if h : n % 2 = 0 then isTrue ⟨n / 2, by omega⟩ else isFalse fun ⟨k, hk⟩ => h (by omega)
inductive Sorted : List Nat → Prop
  | nil : Sorted []
  | one (a) : Sorted [a]
  | cons {a b l} : a ≤ b → Sorted (b :: l) → Sorted (a :: b :: l)
def decSorted : (l : List Nat) → Decidable (Sorted l)
  | [] => isTrue .nil
  | [a] => isTrue (.one a)
  | a :: b :: l =>
    if h : a ≤ b then
      match decSorted (b :: l) with
      | isTrue h' => isTrue (.cons h h')
      | isFalse h' => isFalse fun | .cons _ h'' => h' h''
    else isFalse fun | .cons h' _ => h h'
instance : DecidablePred Sorted := decSorted
structure Rel where
  r : Nat → Nat → Prop
  [dec : ∀ a b, Decidable (r a b)]
instance (R : Rel) (a b : Nat) : Decidable (R.r a b) := R.dec a b
def countRel (R : Rel) (n : Nat) : Nat := ((List.range n).filter fun a => R.r a (n - a)).length
example : decide (Even 10) = true := by decide +kernel
example : decide (Even 11) = false := by decide +kernel
example : (decide (∀ n : Nat, n < 10 → Even (n * (n + 1)))) = true := by decide +kernel
example : decide (Sorted [1, 2, 2, 5]) = true := by decide +kernel
example : decide (Sorted [1, 2, 1, 5]) = false := by decide +kernel
example : decide (Sorted []) = true := by decide +kernel
example : ((if Sorted [3, 2] then 1 else 2)) = 2 := by decide +kernel
example : (countRel { r := (· < ·) } 10) = 5 := by decide +kernel
example : (countRel { r := fun a b => a ∣ b } 12) = 5 := by decide +kernel
example : (countRel { r := fun a b => Even a ∧ Even b } 9) = 0 := by decide +kernel
example : (decide (Even 4 ∧ Sorted [1] ∨ False)) = true := by decide +kernel
example : ((@ite Nat (1 = 1) (isTrue rfl) 3 4)) = 3 := by decide +kernel
example : ((@ite Nat (1 = 2) (isFalse (by decide)) 3 4)) = 4 := by decide +kernel
example : ((@decide (5 = 5) (instDecidableEqNat 5 5))) = true := by decide +kernel
example : ((@decide (5 = 5) (decidable_of_iff (0 = 0) (by simp)))) = true := by decide +kernel
example : ((match decEq 4 5 with | isTrue _ => 1 | isFalse _ => 2)) = 2 := by decide +kernel
example : ((match (inferInstance : Decidable (4 = 4)) with | .isTrue _ => 1 | .isFalse _ => 2)) = 1 := by decide +kernel
example : (Decidable.byCases (p := 3 = 4) (fun _ => 1) (fun _ => 2)) = 2 := by decide +kernel
example : ((Nat.lt_or_ge 3 4 |> fun _ => 6)) = 6 := by decide +kernel
example : (decide (∀ x : Fin 5, ∀ y : Fin 5, x ≤ y ∨ y ≤ x)) = true := by decide +kernel
example : ((∀ x < 5, x < 5 : Bool)) = true := by decide +kernel
example : (decide (1 < 2 ∧ 2 < 3)) = true := rfl
example : (decide (∀ x < 5, x * x < 17)) = true := rfl
example : decide (Sorted [1, 2, 1, 5]) = false := rfl
example : decide (Even 6) = true := by decide
example : (decide (∀ i : Fin 4, i.val < 4)) = true := by decide
example : (decide (∃ x ∈ [3, 5, 8], x % 2 = 0)) = true := by decide
example : ∀ a < 8, ∀ b < 8, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by decide +kernel
example : ∀ s : Fin 3 → Bool, s 0 = s 0 := by intro s; rfl
example : (∀ x ∈ List.range 50, x % 7 < 7) ∧ ¬ (∃ x ∈ List.range 50, x * x = 50) := by decide +kernel
example : ¬ Sorted [2, 1] := by decide +kernel
example : 1000003 ≠ 1000033 ∧ (17 : Nat) ∣ 1000008 - 14 + 14 - 17 := by decide +kernel
