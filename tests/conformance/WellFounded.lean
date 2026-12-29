-- Well-founded recursion that the kernel can still evaluate, plus structural variants of the same functions.
set_option linter.unusedVariables false
def log2' (n : Nat) : Nat := if h : n ≤ 1 then 0 else 1 + log2' (n / 2)
termination_by n
decreasing_by omega
def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
def merge (xs ys : List Nat) : List Nat :=
  match xs, ys with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by xs.length + ys.length
def down (n : Nat) : Nat := if n = 0 then 7 else down (n - 1)
termination_by n
def upTo (lo hi : Nat) (acc : List Nat) : List Nat := if lo < hi then upTo (lo + 1) hi (lo :: acc) else acc
termination_by hi - lo
def digitSum (n : Nat) : Nat := if h : n < 10 then n else n % 10 + digitSum (n / 10)
termination_by n
def modPow (b e m : Nat) : Nat :=
  if h : e = 0 then 1 % m
  else let r := modPow (b * b % m) (e / 2) m
    if e % 2 = 1 then b * r % m else r
termination_by e
decreasing_by omega
def bsearch (f : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : hi ≤ lo + 1 then lo
  else let m := (lo + hi) / 2
    if f m then bsearch f m hi else bsearch f lo m
termination_by hi - lo
decreasing_by all_goals omega
def collatz (n fuel : Nat) : Nat :=
  if h : fuel = 0 ∨ n ≤ 1 then 0
  else 1 + collatz (if n % 2 = 0 then n / 2 else 3 * n + 1) (fuel - 1)
termination_by fuel
def viaSize : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: xs => 1 + viaSize ((x + y) :: xs)
termination_by l => l.length
def raw : Nat → Nat := WellFounded.fix (measure id).wf fun n ih =>
  if h : n = 0 then 7 else ih (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) + 1
def rawLt : Nat → Nat := WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
  if h : n = 0 then 7 else ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)) + n
def structuralAnyway (n : Nat) : Nat := match n with | 0 => 3 | n+1 => structuralAnyway n + 2
termination_by structural n
def twoMeasures (a b : Nat) : Nat := if a = 0 then b else if b = 0 then a else twoMeasures (a - 1) (b - 1) + 1
termination_by a + b
theorem accProof : ∀ n : Nat, Acc (· < ·) n := fun n =>
  Nat.rec (motive := fun n => ∀ m, m ≤ n → Acc (· < ·) m)
    (fun m h => ⟨m, fun k hk => absurd (Nat.lt_of_lt_of_le hk h) (Nat.not_lt_zero k)⟩)
    (fun n ih m h => ⟨m, fun k hk => ih k (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk h))⟩) n n (Nat.le_refl n)
def digitsGo (b n : Nat) (acc : List Nat) : List Nat :=
  if h : n = 0 ∨ b < 2 then acc else digitsGo b (n / b) (n % b :: acc)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)
example : log2' 0 = 0 := by decide +kernel
example : log2' 1 = 0 := by decide +kernel
example : log2' 1000 = 9 := by decide +kernel
example : log2' (2^64) = 64 := by decide +kernel
example : log2' (2^64 - 1) = 63 := by decide +kernel
example : gcd' 48 36 = 12 := by decide +kernel
example : gcd' 0 5 = 5 := by decide +kernel
example : gcd' 5 0 = 5 := by decide +kernel
example : gcd' (2^100) (6^30) = 1073741824 := by decide +kernel
example : gcd' 832040 514229 = 1 := by decide +kernel
example : ((merge [1,3,5] [2,4]).foldl (fun a x => 10 * a + x) 0) = 12345 := by decide +kernel
example : (merge [] [2,4]).length = 2 := by decide +kernel
example : ((merge [1,3,5,7,9,11] [0,2,4,4,6]).foldl (fun a x => 100 * a + x) 0) = 1020304040506070911 := by decide +kernel
example : down 0 = 7 := by decide +kernel
example : down 1 = 7 := by decide +kernel
example : down 500 = 7 := by decide +kernel
example : ((upTo 3 9 []).foldl (fun a x => 10 * a + x) 0) = 876543 := by decide +kernel
example : (upTo 9 3 []).length = 0 := by decide +kernel
example : digitSum 987654321 = 45 := by decide +kernel
example : digitSum (2^200) = 256 := by decide +kernel
example : modPow 3 1000 1000003 = 73216 := by decide +kernel
example : modPow 2 (2^64) 1000003 = 560597 := by decide +kernel
example : modPow 5 0 1 = 0 := by decide +kernel
example : (bsearch (fun m => m * m ≤ 2000000) 0 2000000) = 1414 := by decide +kernel
example : (bsearch (fun m => m ^ 3 ≤ 2 ^ 90) 0 (2 ^ 64)) = 1073741824 := by decide +kernel
example : collatz 27 200 = 111 := by decide +kernel
example : collatz 27 20 = 20 := by decide +kernel
example : viaSize [1, 2, 3, 4, 5] = 19 := by decide +kernel
example : viaSize [9] = 9 := by decide +kernel
example : viaSize [] = 0 := by decide +kernel
example : raw 0 = 7 := by decide +kernel
example : raw 5 = 12 := by decide +kernel
example : raw 50 = 57 := by decide +kernel
example : rawLt 0 = 7 := by decide +kernel
example : structuralAnyway 40 = 83 := by decide +kernel
example : twoMeasures 5 9 = 9 := by decide +kernel
example : twoMeasures 9 5 = 9 := by decide +kernel
example : ((digitsGo 7 123456 []).foldl (fun a x => 10 * a + x) 0) = 1022634 := by decide +kernel
example : (digitsGo 1 123456 []).length = 0 := by decide +kernel
-- Acc.rec on a proof term that reaches constructors.
example : (@Acc.rec Nat (· < ·) (fun _ _ => Nat) (fun x _ ih => if h : x = 0 then 1 else x * ih (x - 1) (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos)) 6 (accProof 6)) = 720 := by decide +kernel
example : (@Acc.rec Nat (· < ·) (fun _ _ => Nat) (fun _ _ _ => 1) 6 (accProof 6)) = 1 := by decide +kernel
example : (@Acc.rec Nat (· < ·) (fun _ _ => Nat → Nat) (fun x _ ih k => if h : x = 0 then k else ih (x - 1) (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) (k + x)) 6 (accProof 6) 100) = 121 := by decide +kernel
example : (WellFounded.fix ⟨accProof⟩ (C := fun _ => Bool) (fun n ih => if h : n = 0 then true else !ih (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos)) 9) = false := by decide +kernel
-- Core functions defined by well-founded recursion or fuel.
example : (Nat.toDigits 10 9075).length = 4 := by decide +kernel
example : (Nat.repr 9075).length = 4 := by decide +kernel
example : ((Nat.repr 9075 == "9075")) = true := by decide +kernel
example : (((Nat.toDigits 2 37).map (fun c => c.toNat - 48)).foldl (fun a x => 10 * a + x) 0) = 100101 := by decide +kernel
example : structuralAnyway 6 = 15 := rfl
example : rawLt 20 = 45 := by decide +kernel
example : gcd' 48 36 = 12 := by unfold gcd'; decide +kernel
example : log2' 1000 = 9 := by simp [log2']
