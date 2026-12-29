/-! Repeated calls take exponential time unless their results are remembered. -/
set_option maxRecDepth 100000

namespace Pair
def run : Nat → Nat × Nat → Nat
  | 0, s => s.1 + s.2
  | n+1, s => (run n (s.1 + 1, s.2) + run n (s.1 + 1, s.2)) % 1000003
example : run 40 (1, 2) ≠ 1000004 := by decide +kernel
end Pair

namespace Record
structure S where
  (x0 x1 x2 x3 : Nat)
def run : Nat → S → Nat
  | 0, s => s.x0 + s.x3
  | n+1, s => (run n { s with x0 := s.x0 + 1 } + run n { s with x0 := s.x0 + 1 }) % 1000003
example : run 60 ⟨1,2,3,4⟩ ≠ 1000004 := by decide +kernel
end Record

namespace WideRecord
structure S where
  (a b c d e f g h i : Nat)
def run : Nat → S → Nat
  | 0, s => s.a + s.h
  | n+1, s => (run n { s with a := s.a + 1 } + run n { s with a := s.a + 1 }) % 1000003
example : run 60 ⟨1,2,3,4,5,6,7,8,9⟩ ≠ 1000004 := by decide +kernel
end WideRecord

namespace Mapped
def run : Nat → List Nat → Nat
  | 0, l => l.foldl (· + ·) 0
  | n+1, l => (run n (l.map (· + 1)) + run n (l.map (· + 1))) % 1000003
example : run 60 [1,2,3] ≠ 1000004 := by decide +kernel
end Mapped

namespace Appended
def f : Nat → List Nat → Nat
 | 0, l => l.length
 | n+1, l => f n (l ++ [n]) + f n (l ++ [n])
example : f 60 [] = 69175290276410818560 := by decide +kernel
end Appended

namespace Measured
def upto : Nat → List Nat | 0 => [] | n+1 => n :: upto n
def f : Nat → List Nat → Nat
 | 0, l => l.length
 | n+1, l => match l.length with
   | 0 => 0
   | k+1 => f n (l ++ [k]) + f n (l ++ [k])
example : f 16 (upto 100) = 7602176 := by decide +kernel
end Measured

namespace LateSharing
def tot (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: l => (g x + tot g l) % 1000003
def h : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => tot (h n) (bif Nat.ble a 2999 then [a] else [a, a])
def warm : Nat → Nat
  | 0 => 0
  | a+1 => (h 3 a + warm a) % 1000003
example : h 40 3000 ≠ 1000004 := by decide +kernel
example : (bif Nat.beq (warm 3000) 1000004 then 0 else h 40 3000) ≠ 1000004 := by decide +kernel
end LateSharing

namespace Trees
inductive Tree where | leaf (n : Nat) | node (l r : Tree)
def size : Tree → Nat
 | .leaf n => n
 | .node l r => size l + size r
def distinct : Nat → Nat → Tree
 | 0, a => .leaf a
 | n+1, a => .node (distinct n (2*a)) (distinct n (2*a+1))
def dup : Nat → Tree
 | 0 => .leaf 1
 | n+1 => .node (dup n) (dup n)
def total : List Tree → Nat
 | [] => 0
 | t :: ts => size t + total ts
example : total [distinct 11 1, dup 40] = 1099517918208 := by decide +kernel
end Trees

namespace OneSite
def dbl (k : Nat) : Nat → Nat → Nat
 | 0, a => a + k
 | n+1, a => dbl k n (2 * a + 1) + dbl k n (2 * a + (if k = 0 then 1 else 2))
-- one call site of dbl: small calls without repetition, then one that needs sharing
def total : Nat → Nat → Nat
 | 0, a => a
 | n+1, a => total n (a + dbl n (if n = 0 then 13 else 4) 0)
example : total 300 0 ≠ 1 := by decide +kernel
end OneSite

/-! Arguments that are rebuilt, shared, or never evaluated. -/

namespace Distance
def dist : Nat → List Nat → List Nat → Nat
 | 0, _, _ => 0
 | n+1, x :: xs, y :: ys => if x = y then dist n xs ys else 1 + min (dist n xs ys) (min (dist n xs (y :: ys)) (dist n (x :: xs) ys))
 | _, xs, ys => xs.length + ys.length
example : dist 100 (List.replicate 20 0) (List.replicate 20 1) = 20 := by decide +kernel
def distChar : Nat → List Char → List Char → Nat
 | 0, _, _ => 0
 | n+1, x :: xs, y :: ys => if x = y then distChar n xs ys else 1 + min (distChar n xs ys) (min (distChar n xs (y :: ys)) (distChar n (x :: xs) ys))
 | _, xs, ys => xs.length + ys.length
example : distChar 100 "aaaaaaaaaaaaaa".toList "bbbbbbbbbbbbbb".toList = 14 := by decide +kernel
end Distance

namespace Interleaved
def il : List Nat → List Nat → List Nat → Bool
 | [], [], [] => true
 | a :: as, [], c :: cs => a = c && il as [] cs
 | [], b :: bs, c :: cs => b = c && il [] bs cs
 | a :: as, b :: bs, c :: cs => (a = c && il as (b :: bs) cs) || (b = c && il (a :: as) bs cs)
 | _, _, _ => false
def row (n k : Nat) : List Nat := List.replicate n 0 ++ [k]
example : il (row 24 1) (row 24 1) (row 48 1 ++ [0]) = false := by decide +kernel
end Interleaved

namespace State
def slow : Nat → Nat → Nat
 | 0, a => a
 | n+1, a => slow n (a+1)
-- nobody ever looks at s
def unused : Nat → Nat → Nat
 | 0, _ => 1
 | 1, _ => 1
 | n+2, s => unused (n+1) (slow 3 s) + unused n (slow 3 (slow 3 s))
example : Nat.ble (unused 60 5) 10000000000000 = true := by decide +kernel
def step (l : List Nat) : List Nat := l.map (· + 1)
def list : Nat → List Nat → Nat
 | 0, s => s.length
 | 1, s => s.length
 | n+2, s => list (n+1) (step s) + list n (step (step s))
example : Nat.ble (list 40 (List.range 300)) 0 = false := by decide +kernel
structure R where (a b c d e f g h i j k l m n o p q : Nat)
def turn (r : R) : R := match r with | ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q⟩ => ⟨b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,a⟩
def record : Nat → R → Nat
 | 0, s => s.a
 | 1, s => s.b
 | n+2, s => record (n+1) (turn s) + record n (turn (turn s))
example : Nat.ble (record 40 ⟨1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17⟩) 0 = false := by decide +kernel
end State

namespace FibTree
inductive T | leaf | node (l r : T)
def fib : Nat → T
 | 0 => .leaf
 | 1 => .leaf
 | n+2 => .node (fib (n+1)) (fib n)
def size : T → Nat → Nat
 | .leaf, _ => 1
 | .node l r, c => size l c + size r c
example : size (fib 60) (State.slow 9 9) = 2504730781961 := by decide +kernel
end FibTree
