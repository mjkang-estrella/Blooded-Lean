-- User inductives: trees, expressions, nested, mutual, indexed, reflexive, recursive with parameters.
inductive Tree (α : Type u) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)
namespace Tree
def size : Tree α → Nat
  | leaf => 0
  | node l _ r => size l + 1 + size r
def depth : Tree α → Nat
  | leaf => 0
  | node l _ r => max (depth l) (depth r) + 1
def mirror : Tree α → Tree α
  | leaf => leaf
  | node l v r => node (mirror r) v (mirror l)
def toList : Tree α → List α → List α
  | leaf, acc => acc
  | node l v r, acc => toList l (v :: toList r acc)
def insert (x : Nat) : Tree Nat → Tree Nat
  | leaf => node leaf x leaf
  | node l v r => if x < v then node (insert x l) v r else if v < x then node l v (insert x r) else node l v r
def mem (x : Nat) : Tree Nat → Bool
  | leaf => false
  | node l v r => if x < v then mem x l else if v < x then mem x r else true
def full : Nat → Nat → Tree Nat
  | 0, _ => leaf
  | n+1, k => node (full n (2*k)) k (full n (2*k+1))
def path : Tree Nat → List Bool → Nat
  | leaf, bs => 1000 + bs.length
  | node _ v _, [] => v
  | node l _ r, b :: bs => match b with | true => path r bs | false => path l bs
end Tree
def code (l : List Nat) : Nat := l.foldl (fun a x => 1000 * a + x) 1
def t1 : Tree Nat := [5, 2, 8, 1, 9, 3, 7].foldl (fun t x => t.insert x) .leaf

example : t1.size = 7 := by decide +kernel
example : t1.depth = 3 := by decide +kernel
example : code (t1.toList []) = 1001002003005007008009 := by decide +kernel
example : code (t1.mirror.toList []) = 1009008007005003002001 := by decide +kernel
example : code (t1.mirror.mirror.toList [77]) = 1001002003005007008009077 := by decide +kernel
example : t1.mem 7 = true := by decide +kernel
example : t1.mem 6 = false := by decide +kernel
example : (Tree.full 7 1).size = 127 := by decide +kernel
example : (Tree.full 6 1).depth = 6 := by decide +kernel
example : (Tree.full 5 1).path [true, false, true] = 13 := by decide +kernel
example : (Tree.full 5 1).mirror.path [true, false, true] = 10 := by decide +kernel
example : (Tree.full 2 1).path [true, false, true, true] = 1002 := by decide +kernel
example : (Tree.node .leaf (Tree.node .leaf 3 .leaf) .leaf : Tree (Tree Nat)).size = 1 := by decide +kernel

-- An expression language with an environment and a stack machine.
inductive Ex where
  | num (n : Nat) | var (i : Nat)
  | add (a b : Ex) | mul (a b : Ex)
  | lett (v b : Ex)
  | ifz (c t e : Ex)
def Ex.eval : Ex → List Nat → Nat
  | num n, _ => n
  | var i, ρ => ρ.getD i 0
  | add a b, ρ => a.eval ρ + b.eval ρ
  | mul a b, ρ => a.eval ρ * b.eval ρ
  | lett v b, ρ => b.eval (v.eval ρ :: ρ)
  | ifz c t e, ρ => match c.eval ρ with | 0 => t.eval ρ | _+1 => e.eval ρ
inductive Op where | push (n : Nat) | load (i : Nat) | plus | times
def Ex.compile : Ex → Option (List Op)
  | num n => some [.push n]
  | var i => some [.load i]
  | add a b => do let x ← a.compile; let y ← b.compile; return x ++ y ++ [.plus]
  | mul a b => do let x ← a.compile; let y ← b.compile; return x ++ y ++ [.times]
  | _ => none
def run (ρ : List Nat) : List Op → List Nat → List Nat
  | [], st => st
  | .push n :: ops, st => run ρ ops (n :: st)
  | .load i :: ops, st => run ρ ops (ρ.getD i 0 :: st)
  | .plus :: ops, x :: y :: st => run ρ ops ((y + x) :: st)
  | .times :: ops, x :: y :: st => run ρ ops ((y * x) :: st)
  | _ :: _, st => st
def e1 : Ex := .lett (.add (.num 3) (.var 0)) (.lett (.mul (.var 0) (.var 1)) (.add (.var 0) (.mul (.var 1) (.var 2))))
def e2 : Ex := .add (.mul (.num 7) (.var 1)) (.mul (.add (.var 0) (.num 1)) (.num (2^40)))
example : e1.eval [10, 20] = 260 := by decide +kernel
example : e1.eval [] = 0 := by decide +kernel
example : (Ex.ifz (.mul (.num 0) (.num 9)) (.num 5) e1).eval [1] = 5 := by decide +kernel
example : (Ex.ifz (.num (2^70)) (.num 5) e1).eval [1] = 8 := by decide +kernel
example : e2.eval [4, 5] = 5497558138915 := by decide +kernel
example : ((e2.compile.map (run [4, 5] · [])).getD [] == [e2.eval [4, 5]]) = true := by decide +kernel
example : e1.compile.isNone = true := by decide +kernel
example : (run [] [.plus, .push 3] [7]).length = 1 := by decide +kernel

-- Nested inductive: children in a List, functions through structural recursion on the nested occurrence.
inductive Rose where | mk (v : Nat) (kids : List Rose)
mutual
def Rose.sum : Rose → Nat
  | .mk v ks => v + Rose.sums ks
def Rose.sums : List Rose → Nat
  | [] => 0
  | k :: ks => Rose.sum k + Rose.sums ks
end
mutual
def Rose.height : Rose → Nat
  | .mk _ ks => 1 + Rose.heights ks
def Rose.heights : List Rose → Nat
  | [] => 0
  | k :: ks => max (Rose.height k) (Rose.heights ks)
end
mutual
def Rose.scale (c : Nat) : Rose → Rose
  | .mk v ks => .mk (c * v) (Rose.scales (c + 1) ks)
def Rose.scales (c : Nat) : List Rose → List Rose
  | [] => []
  | k :: ks => Rose.scale c k :: Rose.scales c ks
end
def rose : Nat → Rose
  | 0 => .mk 1 []
  | n+1 => .mk (n + 2) [rose n, .mk 0 [], rose n]
example : (rose 0).sum = 1 := by decide +kernel
example : (rose 5).sum = 120 := by decide +kernel
example : (rose 5).height = 6 := by decide +kernel
example : ((rose 3).scale 2).sum = 98 := by decide +kernel
example : Rose.sums [rose 1, rose 2, rose 3] = 41 := by decide +kernel
example : (@Rose.rec (fun _ => Nat) (fun _ => Nat) (fun v _ ih => 10 * ih + v) 0 (fun _ _ a b => a + 3 * b) (rose 2)) = 10203 := by decide +kernel
example : (@Rose.rec_1 (fun _ => Nat) (fun _ => Nat) (fun v _ ih => 10 * ih + v) 0 (fun _ _ a b => a + 3 * b) [rose 1, rose 0]) = 105 := by decide +kernel

-- Nested through Option, Prod and Array.
inductive Chain where | nil | link (n : Nat) (next : Option (Nat × Chain))
mutual
def Chain.sum : Chain → Nat
  | .nil => 5
  | .link n o => n + Chain.sumO o
def Chain.sumO : Option (Nat × Chain) → Nat
  | none => 0
  | some p => Chain.sumP p
def Chain.sumP : Nat × Chain → Nat
  | (k, c) => 100 * k + Chain.sum c
end
example : Chain.sum (.link 1 (some (2, .link 3 (some (4, .nil))))) = 609 := by decide +kernel
example : Chain.sum (.link 1 (some (2, .link 3 none))) = 204 := by decide +kernel

-- Mutual inductives with mutual functions.
mutual
inductive Even' where | zero | succ (o : Odd')
inductive Odd' where | succ (e : Even')
end
mutual
def Even'.toNat : Even' → Nat
  | .zero => 0
  | .succ o => o.toNat + 1
def Odd'.toNat : Odd' → Nat
  | .succ e => e.toNat + 1
end
mutual
def isEv : Nat → Bool
  | 0 => true
  | n+1 => isOd n
def isOd : Nat → Bool
  | 0 => false
  | n+1 => isEv n
end
example : (Even'.succ (.succ (.succ (.succ .zero)))).toNat = 4 := by decide +kernel
example : (Odd'.succ (.succ (.succ .zero))).toNat = 3 := by decide +kernel
example : isEv 50 = true := by decide +kernel
example : isOd 50 = false := by decide +kernel
example : isOd 51 = true := by decide +kernel
example : (@Even'.rec (fun _ => Nat) (fun _ => Nat) 7 (fun _ ih => 2 * ih) (fun _ ih => ih + 100) (.succ (.succ (.succ (.succ .zero))))) = 628 := by decide +kernel
example : (@Odd'.rec (fun _ => Nat) (fun _ => Nat) 7 (fun _ ih => 2 * ih) (fun _ ih => ih + 100) (.succ (.succ (.succ .zero)))) = 314 := by decide +kernel

-- Indexed families.
inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n+1)
namespace Vec
def sum : {n : Nat} → Vec Nat n → Nat
  | _, nil => 0
  | _, cons a v => a + sum v
def head : Vec α (n+1) → α | cons a _ => a
def tail : Vec α (n+1) → Vec α n | cons _ v => v
def zip (f : α → β → γ) : {n : Nat} → Vec α n → Vec β n → Vec γ n
  | _, nil, nil => nil
  | _, cons a v, cons b w => cons (f a b) (zip f v w)
def get : {n : Nat} → Vec α n → Fin n → α
  | _, cons a _, ⟨0, _⟩ => a
  | _, cons _ v, ⟨i+1, h⟩ => get v ⟨i, Nat.lt_of_succ_lt_succ h⟩
def iota : (n : Nat) → Vec Nat n
  | 0 => nil
  | n+1 => cons n (iota n)
def len : {n : Nat} → Vec α n → Nat := fun {n} _ => n
end Vec
example : (Vec.iota 10).sum = 45 := by decide +kernel
example : (Vec.iota 4).head = 3 := by decide +kernel
example : (Vec.iota 4).tail.tail.head = 1 := by decide +kernel
example : (((Vec.iota 5).zip (fun a b => a * b + 1) (Vec.iota 5)).sum) = 35 := by decide +kernel
example : (Vec.iota 5).get 0 = 4 := by decide +kernel
example : (Vec.iota 5).get 3 = 1 := by decide +kernel
example : (Vec.iota 9).tail.len = 8 := by decide +kernel
example : (@Vec.rec Nat (fun _ _ => Nat) 1 (fun {n} a _ ih => n * 100 + a + 2 * ih) 4 (Vec.iota 4)) = 1127 := by decide +kernel

-- Reflexive inductives (function valued recursive fields).
inductive W where | zero | sup (f : Bool → W)
def W.count : W → Nat
  | .zero => 1
  | .sup f => W.count (f true) + 2 * W.count (f false)
def W.build : Nat → W
  | 0 => .zero
  | n+1 => .sup fun b => match b with | true => W.build n | false => .sup fun c => if c then .zero else W.build n
inductive NatTree where | tip (n : Nat) | lim (f : Nat → NatTree)
def NatTree.probe : NatTree → List Nat → Nat
  | .tip n, _ => n
  | .lim _, [] => 9999
  | .lim f, i :: is => NatTree.probe (f i) is
def NatTree.grow : Nat → Nat → NatTree
  | 0, s => .tip s
  | n+1, s => .lim fun i => if i = 13 then .tip 0 else grow n (s * 10 + i)
example : (W.build 0).count = 1 := by decide +kernel
example : (W.build 3).count = 187 := by decide +kernel
example : (@W.rec (fun _ => Nat → Nat) (fun k => k) (fun _ ih k => ih true (k + 1) + ih false (2 * k)) (W.build 2) 1) = 49 := by decide +kernel
example : (NatTree.grow 3 1).probe [2, 3, 4] = 1234 := by decide +kernel
example : (NatTree.grow 3 1).probe [2, 13, 4] = 0 := by decide +kernel
example : (NatTree.grow 3 1).probe [2, 3] = 9999 := by decide +kernel

-- Enumerations and constructors with many fields.
inductive Day where | mon | tue | wed | thu | fri | sat | sun deriving DecidableEq
def Day.next : Day → Day
  | mon => tue | tue => wed | wed => thu | thu => fri | fri => sat | sat => sun | sun => mon
def Day.num : Day → Nat | mon => 1 | sat | sun => 100 | _ => 20
inductive Big where
  | a (x : Nat) (y : Bool) (z : List Nat) (w : Nat × Nat) (r : Option Big)
  | b (r₁ r₂ r₃ : Big)
  | c
def Big.f : Big → Nat
  | .a x y z (w₁, w₂) _ => if y then x + z.length * 10 + w₁ * 100 + w₂ * 1000 else 1
  | .b p .c q => 2 * f p + 3 * f q
  | .b p q _ => 5 * f p + 7 * f q
  | .c => 11
example : Day.num (Day.next .mon) = 20 := by decide +kernel
example : (Day.num (Nat.rec Day.mon (fun _ d => d.next) 5)) = 100 := by decide +kernel
example : (decide (Day.sun.next = Day.mon)) = true := by decide +kernel
example : (decide (Day.sun.next = Day.sun)) = false := by decide +kernel
example : Day.sat.ctorIdx = 5 := by decide +kernel
example : (Big.a 1 true [1,2] (3, 4) none).f = 4321 := by decide +kernel
example : (Big.a 1 false [1,2] (3, 4) (some .c)).f = 1 := by decide +kernel
example : (Big.b .c .c (.a 1 true [] (0, 0) none)).f = 25 := by decide +kernel
example : (Big.b .c (.b .c .c .c) .c).f = 440 := by decide +kernel
example : t1.size = 7 := rfl
example : (rose 2).sum = 11 := rfl
example : e1.eval [1, 2] = 8 := rfl
example : (Vec.iota 4).sum = 6 := rfl
example : (W.build 2).count = 37 := rfl
example : (rose 2).height = 3 := by decide
example : isEv 8 = true := by decide
example : t1.mem 3 = true := by decide
