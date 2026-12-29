/-! Recursive functions with fixed parameters. Lean compiles the step function to a
definition that waits for the parameters, `f._f n`. -/
set_option maxRecDepth 100000

-- Every value uses the one before. Calls for all arguments must not start over.
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => falling n k * (n - k)
def total (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (total n k + falling n k) % 1000003
def total' (n : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => total' n k ((a + falling n k) % 1000003)
example : total 60000 1200 = 252732 := by decide +kernel
example : total' 60000 1200 0 = 252732 := by decide +kernel

-- The recursive result is an argument of a function that repeats calls itself.
def ones (m : Nat) : Nat := (2 ^ (48 * m) - 1) / (2 ^ 48 - 1)
def mix (x d m : Nat) : Nat := if x &&& (ones m <<< d) = 0 then x + ones m else x ^^^ (x >>> d) ^^^ ones m
def layer (k : Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | j + 1 => layer k (mix x (2 ^ j) (2 ^ k)) j
def network (k x : Nat) : Nat → Nat
  | 0 => x
  | i + 1 => layer k (network k x i) (i + 1)
example : network 6 5 6 % 1000003 = 363467 := by decide +kernel

-- Two components, an argument that changes and parameters that are functions.
def walk (f : Nat → Nat) (m : Nat) : Nat → Nat → Nat × Nat
  | 0, a => (a, m)
  | n + 1, a => let r := walk f m n (f a); (r.2 % m, r.1 + n)
example : walk (· * 7 % 1009) 1013 300 5 = (812, 1227) := by decide +kernel
def fold {α β : Type} (g : α → β → β) (z : β) (extra : List α) : List α → β
  | [] => extra.foldr g z
  | x :: xs => g x (fold g z extra xs)
example : fold (fun x y => x + 2 * y % 65537) 1 [1, 2, 3] (List.range 500) = 57171 := by decide +kernel
def len {α : Type u} : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1
def grow (α : Type u) (n : Nat) : List α → Nat :=
  n.rec (motive := fun _ => List α → Nat) len (fun _ r xs => r xs + 1)
example : grow Nat 30 [1, 2] + grow Type 4 [] = 36 := by decide +kernel
def ack (m : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | n + 1 => f (ack m f n) + m - m
example : ack 1 (ack 0 (ack 7 (· + 1))) 4 = 125 ∧ ack 2 (ack 0 (ack 7 (· + 1))) 3 ≠ 62 := by decide +kernel
