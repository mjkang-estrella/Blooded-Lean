-- Pattern matching: overlapping, many alternatives, literals, nested and dependent patterns.
set_option linter.unusedVariables false
def f1 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ => 2
  | _, 0 => 3
  | 1, 1 => 4
  | n+1, m+2 => n * 10 + m
  | n+2, 1 => n + 500
def f2 : Nat → Nat
  | 0 => 100 | 1 => 101 | 2 => 102 | 3 => 103 | 5 => 105 | 8 => 108 | 13 => 113 | 21 => 121
  | 1000 => 7 | 65536 => 8 | 4294967296 => 9
  | n => n
def f3 : Nat → Bool → Option Nat → Nat
  | n, true, some m => n + m
  | 0, false, _ => 1
  | n+1, _, none => n * 2
  | _, _, some 7 => 77
  | n, false, some m => n * m
  | 0, true, none => 9
def f4 : List Nat → Nat
  | [] => 0
  | [a] => a
  | [a, b] => a * 10 + b
  | a :: b :: 3 :: _ => a + b + 3000
  | _ :: 2 :: c :: d => c + d.length * 100
  | 9 :: rest => rest.length
  | a :: _ :: c :: _ => a * c
def f5 : (Nat × Nat) × (Nat × Nat) → Nat
  | ((0, a), (0, b)) => a + b
  | ((a, 0), _) => a
  | ((a+1, b), (c, d+1)) => a + b * c + d
  | (_, (c, 0)) => c + 1000
  | (_, (_, d)) => d
def f6 : Sum Nat (Option (List Nat)) → Nat
  | .inl 0 => 1
  | .inl (n+1) => n
  | .inr none => 50
  | .inr (some []) => 60
  | .inr (some (x :: xs)) => x * 100 + xs.length
def f7 : Bool → Bool → Bool → Bool → Nat
  | true, true, _, _ => 1
  | _, _, true, true => 2
  | true, _, true, _ => 3
  | false, true, _, false => 4
  | _, _, _, _ => 5
def f8 : (n : Nat) → Fin n → Nat
  | 0, i => i.elim0
  | 1, _ => 1
  | n+2, ⟨0, _⟩ => n
  | n+2, ⟨i+1, h⟩ => n * 100 + i
def f9 : Char → Nat
  | 'a' => 1 | 'b' => 2 | 'z' => 26 | ' ' => 0
  | c => c.toNat
def f10 (n : Nat) : Nat :=
  match h : n % 3 with
  | 0 => n
  | 1 => n + 10
  | k+2 => k + 20
def f11 (n m : Nat) : Nat :=
  match n, m, n == m with
  | _, _, true => 1
  | 0, x, false => x + 2
  | x+1, y, false => match y with | 0 => x | z+1 => x * z
def f12 (x : Nat) : Nat := match x, x + 1 with | 0, y => y | z+1, 0 => z | z+1, y+1 => z * 10 + y
def f13 (o : Option (Option (Option Nat))) : Nat :=
  match o with
  | none => 0 | some none => 1 | some (some none) => 2 | some (some (some n)) => n + 3
def f14 : Nat → Nat
  | n@(k+1) => n * 10 + k
  | n@0 => n + 5
inductive Color where | r | g | b | rgb (x y z : Nat) | mix (x y : Color)
def Color.f : Color → Color → Nat
  | .r, .r => 0 | .r, .g => 1 | .g, .r => 2 | .b, .b => 3
  | .rgb a _ _, .r => a | .rgb _ a _, .g => a | .rgb _ _ a, .b => a
  | .mix (.rgb a₁ a₂ a₃) .r, .mix .r (.rgb b₁ b₂ b₃) => a₁*b₁ + a₂*b₂ + a₃*b₃
  | .mix p q, .mix s t => Color.f p s + 10 * Color.f q t
  | _, .rgb 1 2 3 => 123
  | _, _ => 1000
example : f1 0 0 = 1 := by decide +kernel
example : f1 0 5 = 2 := by decide +kernel
example : f1 5 0 = 3 := by decide +kernel
example : f1 1 1 = 4 := by decide +kernel
example : f1 1 2 = 0 := by decide +kernel
example : f1 4 7 = 35 := by decide +kernel
example : f1 4 1 = 502 := by decide +kernel
example : ([0, 1, 2, 3, 4, 5, 8, 12, 13, 21, 1000, 65535, 65536].foldl (fun a n => (a * 31 + f2 n)) 0) = 81418866308439034529 := by decide +kernel
example : f2 4294967296 = 9 := by decide +kernel
example : f2 4294967297 = 4294967297 := by decide +kernel
example : f2 (2^32 - 1) = 4294967295 := by decide +kernel
example : f3 3 true (some 4) = 7 := by decide +kernel
example : f3 0 false (some 7) = 1 := by decide +kernel
example : f3 5 false none = 8 := by decide +kernel
example : f3 5 true none = 8 := by decide +kernel
example : f3 5 false (some 7) = 77 := by decide +kernel
example : f3 5 false (some 8) = 40 := by decide +kernel
example : f3 0 true none = 9 := by decide +kernel
example : f4 [] = 0 := by decide +kernel
example : f4 [4] = 4 := by decide +kernel
example : f4 [4, 5] = 45 := by decide +kernel
example : f4 [1, 2, 3, 4] = 3003 := by decide +kernel
example : f4 [1, 2, 4, 4, 4] = 204 := by decide +kernel
example : f4 [9, 1, 4, 4, 4] = 4 := by decide +kernel
example : f4 [8, 1, 4, 4, 4] = 32 := by decide +kernel
example : f5 ((0, 3), (0, 4)) = 7 := by decide +kernel
example : f5 ((0, 0), (1, 4)) = 0 := by decide +kernel
example : f5 ((7, 0), (0, 4)) = 7 := by decide +kernel
example : f5 ((7, 2), (3, 4)) = 15 := by decide +kernel
example : f5 ((7, 2), (3, 0)) = 1003 := by decide +kernel
example : f5 ((0, 2), (3, 9)) = 9 := by decide +kernel
example : f6 (.inl 0) = 1 := by decide +kernel
example : f6 (.inl 10) = 9 := by decide +kernel
example : f6 (.inr none) = 50 := by decide +kernel
example : f6 (.inr (some [])) = 60 := by decide +kernel
example : f6 (.inr (some [4, 5, 6])) = 402 := by decide +kernel
example : ((let b := [true, false]; b.flatMap fun x => b.flatMap fun y => b.flatMap fun z => b.map fun w => f7 x y z w).foldl (fun a x => 10 * a + x) 0) = 1111235524542555 := by decide +kernel
example : f8 1 0 = 1 := by decide +kernel
example : f8 5 0 = 3 := by decide +kernel
example : f8 5 3 = 302 := by decide +kernel
example : f9 'a' = 1 := by decide +kernel
example : f9 'z' = 26 := by decide +kernel
example : f9 'A' = 65 := by decide +kernel
example : f10 9 = 9 := by decide +kernel
example : f10 10 = 20 := by decide +kernel
example : f10 11 = 20 := by decide +kernel
example : f11 4 4 = 1 := by decide +kernel
example : f11 0 4 = 6 := by decide +kernel
example : f11 4 0 = 3 := by decide +kernel
example : f11 4 6 = 15 := by decide +kernel
example : f12 0 = 1 := by decide +kernel
example : f12 6 = 56 := by decide +kernel
example : f13 none = 0 := by decide +kernel
example : f13 (some none) = 1 := by decide +kernel
example : f13 (some (some none)) = 2 := by decide +kernel
example : f13 (some (some (some 5))) = 8 := by decide +kernel
example : f14 0 = 5 := by decide +kernel
example : f14 6 = 65 := by decide +kernel
example : Color.f .g .r = 2 := by decide +kernel
example : Color.f .g .g = 1000 := by decide +kernel
example : Color.f (.rgb 4 5 6) .g = 5 := by decide +kernel
example : Color.f (.rgb 4 5 6) (.rgb 1 2 3) = 123 := by decide +kernel
example : Color.f (.mix (.rgb 1 2 3) .r) (.mix .r (.rgb 4 5 6)) = 32 := by decide +kernel
example : Color.f (.mix .b .g) (.mix .b .r) = 23 := by decide +kernel
example : Color.f (.mix (.mix .r .g) (.rgb 1 2 3)) (.mix (.mix .g .r) .b) = 51 := by decide +kernel
example : ((match 5, 6 with | x, y => x * 10 + y)) = 56 := by decide +kernel
example : ((match [1, 2, 3] with | x :: xs => (match xs with | y :: xs => x * 100 + y * 10 + xs.length | [] => 0) | [] => 1)) = 121 := by decide +kernel
example : ((if let some x := [3, 4].head? then x else 0)) = 3 := by decide +kernel
example : ((if let [x, y] := [3, 4] then x * y else 0)) = 12 := by decide +kernel
example : ((if let [x, y] := [3, 4, 5] then x * y else 0)) = 0 := by decide +kernel
example : ((match (generalizing := false) h : 3 with | 0 => 0 | n+1 => n)) = 2 := by decide +kernel
example : ((match "abc" with | "abd" => 1 | "abc" => 2 | _ => 3)) = 2 := by decide +kernel
example : ((match (3, "x") with | (3, "y") => 1 | (4, "x") => 2 | (_, "x") => 3 | _ => 4)) = 3 := by decide +kernel
example : ((match (5 : Fin 7) with | 0 => 1 | 5 => 2 | _ => 3)) = 2 := by decide +kernel
example : ((match (-3 : Int) with | .ofNat n => n | .negSucc n => n + 100)) = 102 := by decide +kernel
example : ((match (2 : Int) with | -1 => 1 | 2 => 5 | _ => 3)) = 5 := by decide +kernel
example : f1 4 7 = 35 := rfl
example : f4 [1, 2, 4, 4, 4] = 204 := rfl
example : f7 false true false false = 4 := rfl
example : f12 6 = 56 := rfl
example : f2 1000 = 7 := by decide
example : f3 5 false (some 8) = 40 := by decide
example : f5 ((7, 2), (3, 4)) = 15 := by decide
