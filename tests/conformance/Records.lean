import Lean

/-! Loops that take functions from a closed record. The code for a large record can be shared,
but short functions should not become calls, and casts need the types of their arguments.
The same holds for casts in definitions that are too large to expand otherwise.
`scripts/test.py` has a limit for the steps. -/
set_option maxRecDepth 100000

structure Ops where
  table : List Nat
  add : Nat → Nat → Nat := fun a b => (a + b) % 1000003
  sub : Nat → Nat → Nat := fun a b => a - b
  pow : Nat → Nat → Nat := fun a b => a ^ b
  mod : Nat → Nat → Nat := fun a b => a % b
  le : Nat → Nat → Prop := fun a b => a ≤ b
  dec : ∀ a b, Decidable (le a b)
  conv : ∀ {α β : Type}, α = β → α → β := fun h a => h ▸ a
abbrev large : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
  25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]
abbrev make (table : List Nat) (conv : ∀ {α β : Type}, α = β → α → β) : Ops :=
  { table, conv, dec := fun a b => Nat.decLe a b }

def fib : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    let o : Ops := { table := large, dec := fun a b => Nat.decLe a b }
    match o.dec 2 n with
    | .isFalse _ => n
    | .isTrue _ => o.add (fib k (o.sub n 1)) (fib k (o.sub n 2))
def count : Nat → Nat → Nat → Nat
  | 0, x, y => x + y
  | n + 1, x, y =>
    let o : Ops := { table := large, add := fun a b => a + b, dec := fun a b => Nat.decLe a b }
    match x % 3 with
    | 0 => count n (o.add x 1) (o.add (o.add y 1) 1)
    | _ => count n (o.add (o.add x 1) 1) (o.add y 1)
def powers : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    let a : Ops := { table := [], dec := fun a b => Nat.decLe a b }
    let b : Ops := { a with table := [n] }
    let c : Ops := { b with add := fun x y => x + y + 1 }
    let d : Ops := { c with table := [] }
    powers n (d.mod (d.pow (d.add x 1) 60000) 2305843009213693951)

-- The function is only in sight after the record is reduced, or behind many other records.
def viaFunction : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    let o := make large (fun h a => h ▸ a)
    viaFunction n (o.conv (rfl : Nat = Nat) (x * 31 + n) % 1000003)
def viaMatch : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    let o := match [1, 2] with
      | [] => make [] (fun h a => h ▸ a)
      | _ => make large (fun h a => h ▸ a)
    viaMatch n (o.conv (rfl : Nat = Nat) (x * 31 + n) % 1000003)
def viaChain : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    let a := make [] (fun h a => h ▸ a)
    let a : Ops := { a with table := [1] }; let a : Ops := { a with table := [2] }
    let a : Ops := { a with table := [3] }; let a : Ops := { a with table := [4] }
    let a : Ops := { a with table := [5] }; let a : Ops := { a with table := [6] }
    let a : Ops := { a with table := [7] }; let a : Ops := { a with table := [8] }
    let a : Ops := { a with table := [9] }; let a : Ops := { a with table := [10] }
    let a : Ops := { a with table := [11] }; let a : Ops := { a with table := [12] }
    let a : Ops := { a with table := [13] }; let a : Ops := { a with table := [14] }
    let a : Ops := { a with table := [15] }; let a : Ops := { a with table := [16] }
    let a : Ops := { a with table := [17] }; let a : Ops := { a with table := [18] }
    let a : Ops := { a with table := [19] }; let a : Ops := { a with table := [20] }
    let a : Ops := { a with table := [21] }; let a : Ops := { a with table := [22] }
    viaChain n (a.conv (rfl : Nat = Nat) (x * 31 + n) % 1000003)

-- These take types and cast between them, along equations that the caller knows.
def convert (α β : Type) (h : α = β) (n : Nat) (a : α) (f : β → Nat → β) : β :=
  match n % 7 with
  | 0 => f (h ▸ a) (n * 3 + 1)
  | 1 => f (f (h ▸ a) (n * 5 + 2)) (n / 3)
  | 2 => f (h ▸ a) (n * 7 + 3)
  | 3 => f (f (h ▸ a) (n * 11 + 4)) (n / 5)
  | 4 => f (h ▸ a) (n * 13 + 5)
  | 5 => f (f (h ▸ a) (n * 17 + 6)) (n / 7)
  | _ => h ▸ a
def converts : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => converts n (convert Nat Nat rfl n x fun a b => (a * 31 + b) % 1000003)
theorem halves (n : Nat) : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
def digit {motive : Nat → Type} (zero : motive 0) (step : ∀ n b, motive n → motive (2 * n + b))
    (n : Nat) (rest : motive (n / 2)) : motive n :=
  if h : n = 0 then congrArg motive h.symm ▸ zero else congrArg motive (halves n) ▸ step (n / 2) (n % 2) rest
def digits : (fuel n : Nat) → (fun _ : Nat => Nat) n
  | 0, _ => 0
  | k + 1, n => digit (motive := fun _ => Nat) 0 (fun n b s => (s * 7 + 3 * n + b) % 1000003) n (digits k (n / 2))
-- The cast in this one never runs. Its many uses must not turn the last cast into a call.
def seldom {α β : Type} (h : α = β) (a : α → Nat) (b : Nat → β) (n : Nat) (x : α) : β :=
  if n = 0 then h ▸ x
  else if n % 3 = 0 then b ((a x * 3 + n) % 10007)
  else if n % 3 = 1 then b ((a x * 5 + 7) % 10007)
  else b ((a x + 1) % 10007)
abbrev use (s n i : Nat) : Nat := seldom (rfl : Nat = Nat) (fun x => x) (fun x => x) (n + i) (s + i)
def crowd (s n : Nat) : Nat :=
  let t := use s n 1 + use s n 2 + use s n 3 + use s n 4 + use s n 5 + use s n 6 + use s n 7 + use s n 8 +
    use s n 9 + use s n 10 + use s n 11 + use s n 12 + use s n 13 + use s n 14 + use s n 15 + use s n 16
  if t % 2 = 0 then cast (rfl : Nat = Nat) (t % 100003) else t % 50021
-- The same for the copies of a local function.
inductive Scale | same | byte | word | kilo | half | third | deca | dozen
def scale {α β : Type} (h : α = β) (a : α → Nat) (b : Nat → β) (u : Scale) (x : α) : β :=
  match u with
  | .same => cast h x | .byte => b (a x) | .word => b (a x * 4) | .kilo => b (a x * 1024)
  | .half => b (a x / 2) | .third => b (a x / 3) | .deca => b (a x * 10) | .dozen => b (a x * 12)
def pickScale (n : Nat) : Scale := match n % 4 with | 0 => .byte | 1 => .word | 2 => .kilo | _ => .dozen
abbrev scaled (k x : Nat) : Nat := scale (rfl : Nat = Nat) (fun x => x) (fun x => x) (pickScale k) x
def checksum (k count : Nat) : Nat :=
  let start := scaled k 5 + scaled (k + 1) 7 + scaled (k + 2) 9 + scaled (k + 3) 11 + scaled (k + 4) 13
  let mix := fun (a b : Nat) => (a * 3 + b) % 65521
  if start = 0 then 0 else (List.range count).foldl (fun s n => mix (mix (mix (mix s n) (n + 1)) (n + 2)) (n + 3)) start

example : Nat.beq (fib 16 16) 987 = true := by decide +kernel
example : Nat.beq (count 20000 1 1) 60002 = true := by decide +kernel
example : Nat.beq (powers 40 1) 2302597063562576390 = true := by decide +kernel
example : Nat.beq (viaFunction 500 1) 57058 = true := by decide +kernel
example : Nat.beq (viaMatch 500 1) 57058 = true := by decide +kernel
example : Nat.beq (viaChain 200 1) 842343 = true := by decide +kernel
example : Nat.beq (converts 500 1) 726508 = true := by decide +kernel
example : Nat.beq (digits 400 (3 ^ 200)) 73915 = true := by decide +kernel
example : Nat.beq ((List.range 1000).foldl crowd 1) 78690 = true := by decide +kernel
example : Nat.beq (checksum 5 6000) 63639 = true := by decide +kernel
-- One proof with several terms: the later ones need the types, the first one does not.
theorem together : (Nat.beq (fib 14 14) 377 && Nat.beq (viaMatch 200 1) 842343 && Nat.beq (viaChain 100 1) 868835) = true := by
  decide +kernel
