-- Structural recursion on lists, core list functions and folds.
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs
def alt : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: _ :: xs => x + alt xs
def app {α : Type _} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: app xs ys
def revOnto {α : Type _} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revOnto xs (x :: acc)
def merge2 : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | f+1, x :: xs, y :: ys => if x ≤ y then x :: merge2 f xs (y :: ys) else y :: merge2 f (x :: xs) ys
def insert' (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert' x ys
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insert' x (isort xs)
-- Base-1000 encoding of a list gives a single Nat to compare.
def code (l : List Nat) : Nat := l.foldl (fun a x => 1000 * a + x) 1
def splitPairs : List (Nat × Nat) → List Nat × List Nat
  | [] => ([], [])
  | (a, b) :: xs => let (as, bs) := splitPairs xs; (a :: as, b :: bs)
def zipW (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => f x y :: zipW f xs ys
  | _, _ => []
def elem' (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => x == y || elem' x ys
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if elem' x xs then dedup xs else x :: dedup xs
def cps : List Nat → (Nat → Nat) → Nat
  | [], k => k 0
  | x :: xs, k => cps xs (fun r => k (x + 2 * r))
def dlist : List Nat → List Nat → List Nat
  | [] => fun ys => ys
  | x :: xs => fun ys => dlist xs (x :: ys)
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i
def weights : List Nat → List Nat → Nat
  | w :: ws, x :: xs => w * x + weights ws xs
  | [], _ :: _ => 7
  | _ :: _, [] => 11
  | [], [] => 0
def horner (x : Nat) (cs : List Nat) : Nat := cs.foldr (fun c r => c + x * r) 0
def a : List Nat := [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5]
def b : List Nat := [2, 7, 1, 8, 2, 8]

example : sum [] = 0 := by decide +kernel
example : sum a = 44 := by decide +kernel
example : sum (app a b) = 72 := by decide +kernel
example : alt a = 24 := by decide +kernel
example : alt b = 5 := by decide +kernel
example : alt [42] = 42 := by decide +kernel
example : code (app a b) = 1003001004001005009002006005003005002007001008002008 := by decide +kernel
example : code (revOnto a b) = 1005003005006002009005001004001003002007001008002008 := by decide +kernel
example : code (isort a) = 1001001002003003004005005005006009 := by decide +kernel
example : code (merge2 30 (isort a) (isort b)) = 1001001001002002002003003004005005005006007008008009 := by decide +kernel
example : code (merge2 3 (isort a) (isort b)) = 1001001001 := by decide +kernel
example : code (dedup a) = 1004001009002006003005 := by decide +kernel
example : code (splitPairs [(1,2),(3,4),(5,6)]).1 = 1001003005 := by decide +kernel
example : code (splitPairs [(1,2),(3,4),(5,6)]).2 = 1002004006 := by decide +kernel
example : (code (zipW (fun x y => x * y) a b)) = 1006007004008010072 := by decide +kernel
example : code (zipW Nat.sub b a) = 1000006000007000000 := by decide +kernel
example : elem' 9 a = true := by decide +kernel
example : elem' 7 a = false := by decide +kernel
example : cps [1,2,3,4] id = 49 := by decide +kernel
example : (cps [1,2,3,4] (fun r => r * r)) = 2401 := by decide +kernel
example : code (dlist a b) = 1005003005006002009005001004001003002007001008002008 := by decide +kernel
example : (subsets [1,2,3,4,5]).length = 32 := by decide +kernel
example : sum ((subsets [1,2,3,4]).map sum) = 80 := by decide +kernel
example : (perms [1,2,3,4]).length = 24 := by decide +kernel
example : sum ((perms [1,2,3]).map code) = 6012012012 := by decide +kernel
example : weights a b = 118 := by decide +kernel
example : weights b a = 114 := by decide +kernel
example : weights b b = 186 := by decide +kernel
example : weights [] [] = 0 := by decide +kernel
example : horner 10 a = 53562951413 := by decide +kernel
example : horner (2^70) [1,2,3] = 4181389724724491839040308359363002604978177 := by decide +kernel
example : a.length = 11 := by decide +kernel
example : a.reverse.head! = 5 := by decide +kernel
example : a.getLast! = 5 := by decide +kernel
example : a[3]! = 1 := by decide +kernel
example : a[100]! = 0 := by decide +kernel
example : a.getD 5 0 = 9 := by decide +kernel
example : a.getD 50 77 = 77 := by decide +kernel
example : code (a.map (· + 1)) = 1004002005002006010003007006004006 := by decide +kernel
example : (code (a.filter (fun x => x % 2 == 0))) = 1004002006 := by decide +kernel
example : (a.foldr (fun x r => x + 3 * r) 0) = 404340 := by decide +kernel
example : (a.foldl (fun r x => x + 3 * r) 0) = 231476 := by decide +kernel
example : code (a.take 3 ++ a.drop 9) = 1003001004003005 := by decide +kernel
example : (a.any (· > 8)) = true := by decide +kernel
example : (a.all (· > 8)) = false := by decide +kernel
example : a.contains 2 = true := by decide +kernel
example : code (List.range 7) = 1000001002003004005006 := by decide +kernel
example : code (List.replicate 4 9) = 1009009009009 := by decide +kernel
example : (List.range 200).foldl (· + ·) 0 = 19900 := by decide +kernel
example : (((List.range 40).map fun i => (List.range i).length).foldl (· + ·) 0) = 780 := by decide +kernel
example : (code ((a.zip b).map fun p => p.1 * 10 + p.2)) = 1032017041018052098 := by decide +kernel
example : ((a.find? (· > 4)).getD 0) = 5 := by decide +kernel
example : ((a.find? (· > 40)).getD 0) = 0 := by decide +kernel
example : (code (a.partition (· < 4)).2) = 1004005009006005005 := by decide +kernel
example : a.max?.getD 0 = 9 := by decide +kernel
example : code ([[1,2],[],[3]].flatten) = 1001002003 := by decide +kernel
example : ((a == b)) = false := by decide +kernel
example : ((a == app a [])) = true := by decide +kernel
example : (decide (revOnto (revOnto a []) [] = a)) = true := by decide +kernel
example : a.count 5 = 3 := by decide +kernel
example : code (a.eraseIdx 2) = 1003001001005009002006005003005 := by decide +kernel
example : code (a.set 2 99) = 1003001099001005009002006005003005 := by decide +kernel
example : a.idxOf 9 = 5 := by decide +kernel
example : (code (a.dropWhile (· != 5))) = 1005009002006005003005 := by decide +kernel
example : (code (a.takeWhile (· != 5))) = 1003001004001 := by decide +kernel
example : [true, false, true].and = false := by decide +kernel
example : [true, false, true].or = true := by decide +kernel
example : sum (List.replicate 500 3) = 1500 := by decide +kernel
example : sum a = 44 := rfl
example : code (isort [3,1,2]) = 1001002003 := rfl
example : code (revOnto [1,2] [3]) = 1002001003 := rfl
example : cps [1,2,3] id = 17 := rfl
example : (subsets [1,2,3]).length = 8 := rfl
example : alt a = 24 := by decide
example : elem' 9 a = true := by decide
example : code (dedup [1,2,1,3]) = 1002001003 := by decide
example : (perms [1,2,3]).length = 6 := by decide
