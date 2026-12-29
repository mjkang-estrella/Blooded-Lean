-- let, have, shadowing, unused binders and deep de Bruijn nesting.
set_option linter.unusedVariables false
example : (let x := 3; x + x) = 6 := by decide +kernel
example : (let x := 3; let x := x + 1; let x := x * x; x) = 16 := by decide +kernel
example : (let x := 3; let y := x + 1; let x := y * 10; x + y) = 44 := by decide +kernel
example : (let x := 3; let _ := 7; let _ := 8; x) = 3 := by decide +kernel
example : (have x := 3; x + x) = 6 := by decide +kernel
example : (have x := 3; have x := x + 1; x * x) = 16 := by decide +kernel
example : (have : Nat := 4; this + 1) = 5 := by decide +kernel
example : ((let f := fun x => x + 1; let x := 10; f (f x))) = 12 := by decide +kernel
example : ((let y := 5; let f := fun x => x + y; let y := 100; f y)) = 105 := by decide +kernel
example : ((let y := 5; fun x => x + y) 6) = 11 := by decide +kernel
example : ((let y := 5; let g := (fun x y => x * 10 + y); g) 6 7) = 67 := by decide +kernel
example : ((fun x => let x := x + 1; (fun x => let x := x * 2; x) x) 4) = 10 := by decide +kernel
example : ((fun _ => 5) 6) = 5 := by decide +kernel
example : ((fun x _ => x) 6 7) = 6 := by decide +kernel
example : ((fun _ x => x) 6 7) = 7 := by decide +kernel
example : ((fun x x_1 x_2 => x_1) 6 7 8) = 7 := by decide +kernel
example : ((fun a b c d e f g h => a + 10*b + 100*c + 1000*d + 10000*e + 100000*f + 1000000*g + 10000000*h) 1 2 3 4 5 6 7 8) = 87654321 := by decide +kernel
example : ((fun a => fun b => fun c => (fun a => a + b) c * a) 2 3 4) = 14 := by decide +kernel
example : ((fun a b => (fun b a => a * 10 + b) a b) 1 2) = 21 := by decide +kernel
example : ((fun f => f 1 2) (fun a b => a * 10 + b)) = 12 := by decide +kernel
example : ((fun f a b => f b a) (fun a b => a * 10 + b) 1 2) = 21 := by decide +kernel
example : ((fun g : (Nat → Nat) → Nat => g (fun x => g (fun y => x * 10 + y))) (fun f => f 1 + f 2)) = 66 := by decide +kernel
example : ((fun (x : Nat) (h : x = x) => x + 1) 4 rfl) = 5 := by decide +kernel
example : ((fun (α : Type) (x : α) (f : α → Nat) => f x) Nat 4 Nat.succ) = 5 := by decide +kernel
example : ((fun (α : Type) (x : α) (f : α → Nat) => f x) (Nat → Nat) (fun x => x + 5) (fun f => f 6)) = 11 := by decide +kernel
example : (let ⟨a, b⟩ := (3, 4); a * 10 + b) = 34 := by decide +kernel
example : (let (a, b, c) := (3, 4, 5); a * 100 + b * 10 + c) = 345 := by decide +kernel
example : (let p := (3, 4); let (b, a) := p; a * 10 + b) = 43 := by decide +kernel
example : ((let a := 1; let b := a + a; let c := b + b; let d := c + c; let e := d + d; let f := e + e; a + b + c + d + e + f)) = 63 := by decide +kernel
example : ((let a := 2; let a := a * a; let a := a * a; let a := a * a; let a := a * a; let a := a * a; a * a)) = 18446744073709551616 := by decide +kernel
example : ((let f := fun (n : Nat) => let m := n + 1; fun (k : Nat) => let n := m * k; n + m; f 2 3 + f 3 2)) = 24 := by decide +kernel
example : ((let x := 1; let f := fun y => x + y; let x := 2; let g := fun y => f y * x; let x := 3; let h := fun y => g y - x; h 10 + x)) = 22 := by decide +kernel
example : ((let b := true; let b := !b; let b := !b && b; b)) = false := by decide +kernel
example : ((let xs := [1, 2, 3]; let ys := xs.map (fun x => let y := x * x; y + x); ys.foldl (fun x y => x * 100 + y) 0)) = 20612 := by decide +kernel
def deep10 (a b c d e f g h i j : Nat) : Nat :=
  let k := a - b; let l := c + d; let m := e * f; let n := g / (h + 1); let o := i % (j + 1)
  (fun p q r => let s := p + q; let t := r + k; (fun u v => u * 1000000 + v * 10000 + s * 100 + t + l + o) (m + a) (n + j)) (k + o) (l + n) (m + b)
example : deep10 9 2 3 4 5 6 7 1 9 3 = 39061847 := by decide +kernel
example : deep10 0 0 0 0 0 0 0 0 0 0 = 0 := by decide +kernel
example : deep10 1 2 3 4 5 6 7 8 9 10 = 31101648 := by decide +kernel
-- Loops whose bodies capture several levels of environment.
def capt : Nat → (Nat → Nat) → Nat → Nat
  | 0, k, x => k x
  | n+1, k, x => let y := x + n; capt n (fun z => let x := z * 2; k (x + y)) (x + 1)
example : capt 0 id 5 = 5 := by decide +kernel
example : capt 1 id 5 = 17 := by decide +kernel
example : capt 6 id 5 = 1334 := by decide +kernel
example : (capt 5 (fun x => x % 1000) 7) = 725 := by decide +kernel
def adders : List (Nat → Nat) := [1, 2, 3].map fun i => let j := i * i; fun x => x + i * 10 + j
example : (adders.foldl (fun a f => f (2 * a)) 0) = 131 := by decide +kernel
example : (adders.map (· 100)).foldl (· + ·) 0 = 374 := by decide +kernel
def nested (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n
    (fun i outer => Nat.rec (motive := fun _ => Nat) outer (fun j inner => inner + i * n + j) i) n
example : nested 0 = 0 := by decide +kernel
example : nested 1 = 1 := by decide +kernel
example : nested 5 = 165 := by decide +kernel
def where1 (x : Nat) : Nat := a * b + c 2
where
  a := x + 1
  b := let x := x * 3; x + 2
  c (y : Nat) := let rec d (x : Nat) := x * y; d (x * y)
example : where1 3 = 56 := by decide +kernel
example : ((fun x => match x with | 0 => x | y+1 => (fun x => x * 10 + y) (y + x)) 4) = 73 := by decide +kernel
example : ((fun (x y : Nat) => match y, x with | 0, z => z | y+1, x => x * 10 + y) 3 6) = 35 := by decide +kernel
example : ((fun x => (match x with | (a, b) => fun c => a * c + b) 10) (3, 4)) = 34 := by decide +kernel
example : ((fun f => (fun x => f (f x)) (f 1)) (fun x => 3 * x + 1)) = 40 := by decide +kernel
example : (((fun x => (fun y => (fun z => (fun w => w + 2 * z + 4 * y + 8 * x) (z + 1)) (y + 1)) (x + 1)) 1)) = 26 := by decide +kernel
example : ((fun x : Nat × (Nat × Nat) => let ⟨a, b, c⟩ := x; let ⟨c, a⟩ := (a, c); a * 100 + b * 10 + c) (1, 2, 3)) = 321 := by decide +kernel
example : ((let f : Nat → Nat → Nat := fun x => (fun y => fun x => x - y) (x + 1); f 3 10)) = 6 := by decide +kernel
example : (let x := 3; let x := x + 1; let x := x * x; x) = 16 := rfl
example : ((let y := 5; let f := fun x => x + y; let y := 100; f y)) = 105 := rfl
example : deep10 9 2 3 4 5 6 7 1 9 3 = 39061847 := rfl
example : capt 3 id 5 = 113 := rfl
example : nested 3 = 19 := by decide
example : ((fun a b => (fun b a => a * 10 + b) a b) 1 2) = 21 := by decide
example : (let x := 3; let y := x + 1; let x := y * 10; x + y) = 44 := by decide
