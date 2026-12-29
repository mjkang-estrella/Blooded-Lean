-- Each of these is linear with call by need and exponential if a shared value is recomputed.
set_option linter.unusedVariables false
def dbl : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => dbl n (x + x)
def dup : Nat → Nat
  | 0 => 1
  | n+1 => dup n + dup n
def dupLet : Nat → Nat
  | 0 => 1
  | n+1 => let r := dupLet n; r + r
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n
def pairFib : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 => ((pairFib n).2, (pairFib n).1 + (pairFib n).2)
def pairFibLet : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 => let (a, b) := pairFibLet n; (b, a + b)
def three : Nat → Nat
  | 0 => 1
  | n+1 => (three n + three n * three n) % 1000003
def thunkTwice (f : Unit → Nat) : Nat := f () + f ()
def squareChain : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => squareChain n (x * x % 1000003)
def branchy : Nat → Nat
  | 0 => 3
  | n+1 => if branchy n % 2 = 0 then branchy n / 2 else 3 * branchy n + 1
def maxDup : Nat → Nat
  | 0 => 0
  | n+1 => max (maxDup n) (maxDup n + 1)
def boolDup : Nat → Bool
  | 0 => true
  | n+1 => (boolDup n && boolDup n) || !(boolDup n)
inductive T where | tip | bin (l r : T)
def T.full : Nat → T
  | 0 => .tip
  | n+1 => let t := T.full n; .bin t t
def T.left : T → Nat
  | .tip => 0
  | .bin l _ => l.left + 1
def T.size : T → Nat
  | .tip => 1
  | .bin l r => l.size + r.size
def listDup : Nat → List Nat
  | 0 => [1]
  | n+1 => ((listDup n).headD 0 + (listDup n).headD 0) :: listDup n
def funDup : Nat → Nat → Nat
  | 0 => fun x => x + 1
  | n+1 => let f := funDup n; fun x => f x
def slow (n : Nat) : Nat := dbl 20 n % 97 + (List.range 60).foldl (· + ·) 0
def useMany (x : Nat) : Nat := x + x * x + (x - 1) + x % 10 + (x + x + x + x)
def table : List Nat := (List.range 30).map fun i => i * i % 17
def lookups (t : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => t.getD (n % 30) 0 + lookups t n
example : dbl 64 1 = 18446744073709551616 := by decide +kernel
example : dbl 300 1 % 1000003 = 469081 := by decide +kernel
example : dup 10 = 1024 := by decide +kernel
example : dup 40 = 1099511627776 := by decide +kernel
example : dup 200 % 1000003 = 973692 := by decide +kernel
example : dupLet 40 = 1099511627776 := by decide +kernel
example : dupLet 200 % 1000003 = 973692 := by decide +kernel
example : fib 30 = 832040 := by decide +kernel
example : fib 90 = 2880067194370816120 := by decide +kernel
example : fib 200 = 280571172992510140037611932413038677189525 := by decide +kernel
example : (pairFib 20).1 = 6765 := by decide +kernel
example : (pairFib 60).1 = 1548008755920 := by decide +kernel
example : (pairFibLet 90).1 = 2880067194370816120 := by decide +kernel
example : three 25 = 809956 := by decide +kernel
example : three 60 = 719497 := by decide +kernel
example : (thunkTwice (fun _ => slow 5)) = 3600 := by decide +kernel
example : (thunkTwice (fun _ => thunkTwice (fun _ => thunkTwice (fun _ => slow 5)))) = 14400 := by decide +kernel
example : squareChain 60 12345 = 724764 := by decide +kernel
example : branchy 12 = 2 := by decide +kernel
example : branchy 30 = 2 := by decide +kernel
example : maxDup 30 = 30 := by decide +kernel
example : boolDup 30 = true := by decide +kernel
example : (T.full 60).left = 60 := by decide +kernel
example : (T.full 40).size = 1099511627776 := by decide +kernel
example : (listDup 30).headD 0 = 1073741824 := by decide +kernel
example : (listDup 30).length = 31 := by decide +kernel
example : funDup 30 5 = 6 := by decide +kernel
example : useMany (slow 3) = 3207679 := by decide +kernel
example : useMany (useMany (useMany (slow 3))) = 105868126676599143369891869 := by decide +kernel
example : ((fun x => x + x) ((fun x => x + x) ((fun x => x + x) ((fun x => x + x) (slow 1))))) = 28416 := by decide +kernel
example : (let a := slow 1; let b := a + a; let c := b + b; let d := c + c; let e := d + d; let f := e + e; f + f) = 113664 := by decide +kernel
example : (let a := slow 1; let b := fun k => a + k; b 1 + b 2 + b 3 + b (b 4)) = 8890 := by decide +kernel
example : (let p := (slow 1, slow 2); p.1 + p.2 + p.1 * p.2) = 3168390 := by decide +kernel
example : (let p := (slow 1, slow 2); let q := (p, p); q.1.1 + q.2.1 + q.1.2 + q.2.2) = 7116 := by decide +kernel
example : lookups table 60 = 484 := by decide +kernel
example : lookups ((List.range 30).map slow) 30 = 54449 := by decide +kernel
example : (List.replicate 40 (slow 7)).foldl (· + ·) 0 = 72480 := by decide +kernel
example : (([1, 2, 3, 4, 5, 6, 7, 8].map (fun k => k * slow 7)).foldl (· + ·) 0) = 65232 := by decide +kernel
example : ((List.range 25).foldl (fun a _ => a + a) 1) = 33554432 := by decide +kernel
example : ((List.range 25).foldr (fun _ a => a + a) 1) = 33554432 := by decide +kernel
example : ((List.range 25).foldl (fun p _ => (p.1 + p.2, p.1 * 2 + p.2)) (1, 1) |>.2) = 4478554083 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 1 (fun _ r => r + r + r) 40) = 12157665459056928801 := by decide +kernel
example : (@Nat.rec (fun _ => Nat × Nat) (1, 1) (fun _ r => (r.1 + r.2, r.1 + r.2 + r.1)) 40 |>.1) = 1746860020068409 := by decide +kernel
example : (@Nat.rec (fun _ => Nat → Nat) (fun x => x) (fun _ r x => r (x + x)) 100 1) = 1267650600228229401496703205376 := by decide +kernel
example : (@Nat.rec (fun _ => Nat → Nat) (fun x => x) (fun _ r x => r x + r x) 12 1) = 4096 := by decide +kernel
example : dup 8 = 256 := rfl
example : dupLet 8 = 256 := rfl
example : fib 15 = 610 := rfl
example : (pairFibLet 15).1 = 610 := rfl
example : dup 8 = 256 := by decide
example : (T.full 6).size = 64 := by decide
