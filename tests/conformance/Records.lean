import Lean

/-! Loops that take functions from a closed record. The code for a large record can be shared,
but short functions should not become calls, and casts need the types of their arguments.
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
def make (table : List Nat) (conv : ∀ {α β : Type}, α = β → α → β) : Ops :=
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
    let o := match large with
      | [] => make [] (fun h a => h ▸ a)
      | t => make t (fun h a => h ▸ a)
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

example : Nat.beq (fib 16 16) 987 = true := by decide +kernel
example : Nat.beq (count 20000 1 1) 60002 = true := by decide +kernel
example : Nat.beq (powers 40 1) 2302597063562576390 = true := by decide +kernel
example : Nat.beq (viaFunction 500 1) 57058 = true := by decide +kernel
example : Nat.beq (viaMatch 500 1) 57058 = true := by decide +kernel
example : Nat.beq (viaChain 200 1) 842343 = true := by decide +kernel
-- One proof with several terms: the later ones need the types, the first one does not.
theorem together : (Nat.beq (fib 14 14) 377 && Nat.beq (viaMatch 200 1) 842343 && Nat.beq (viaChain 100 1) 868835) = true := by
  decide +kernel
