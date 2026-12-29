-- Structural recursion on Nat through the equation compiler.
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)
def fibAcc : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n+1, a, b => fibAcc n b (a+b)
-- Four accumulators that are permuted at every step.
def rot : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, a, b, c, d => a + 10*b + 100*c + 1000*d
  | n+1, a, b, c, d => rot n b c d (a+1)
-- The recursion argument is in the middle.
def mid (a : Nat) : Nat → Nat → Nat
  | 0, b => a * b
  | n+1, b => mid a n (b + a) + 1
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)
def ack : Nat → Nat → Nat
  | 0 => fun n => n + 1
  | m+1 => fun n => Nat.rec (ack m 1) (fun _ r => ack m r) n
def isEven : Nat → Bool
  | 0 => true
  | n+1 => !isEven n
def mod3 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2
  | n+3 => mod3 n
-- Recursion that returns a function, with a function valued accumulator.
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => id
  | n+1 => fun x => f (iter f n x)
def iterK (f : Nat → Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0, k => k
  | n+1, k => iterK f n (fun x => k (f x))
-- Recursion under a binder.
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => sumUpTo f n + f (n+1)
def nestSum : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => sumUpTo (fun i => nestSum n (m + i)) 2
def collatzSteps : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | _+1, 1 => 0
  | fuel+1, n => 1 + collatzSteps fuel (if n % 2 = 0 then n / 2 else 3 * n + 1)
def powMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | fuel+1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b * powMod m fuel (b * b % m) (e / 2) % m
    else powMod m fuel (b * b % m) (e / 2)
def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel+1, r => if (r+1)*(r+1) ≤ n then isqrtAux n fuel (r+1) else r
def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, n => if n = 0 then [] else n % b :: digits b fuel (n / b)
def sub' : Nat → Nat → Nat
  | n, 0 => n
  | 0, _+1 => 0
  | n+1, m+1 => sub' n m
def leb : Nat → Nat → Bool
  | 0, _ => true
  | _+1, 0 => false
  | n+1, m+1 => leb n m
def minFac (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f+1, k => if n % k == 0 then k else minFac n f (k+1)
def tri : Nat → Nat
  | 0 => 0
  | n@(m+1) => n + tri m

example : fact 0 = 1 := by decide +kernel
example : fact 1 = 1 := by decide +kernel
example : fact 5 = 120 := by decide +kernel
example : fact 25 = 15511210043330985984000000 := by decide +kernel
example : fact 200 % 1000000007 = 722479105 := by decide +kernel
example : fib 0 = 0 := by decide +kernel
example : fib 1 = 1 := by decide +kernel
example : fib 2 = 1 := by decide +kernel
example : fib 24 = 46368 := by decide +kernel
example : fibAcc 100 0 1 = 354224848179261915075 := by decide +kernel
example : fibAcc 400 0 1 = 176023680645013966468226945392411250770384383304492191886725992896575345044216019675 := by decide +kernel
example : rot 0 1 2 3 4 = 4321 := by decide +kernel
example : rot 1 1 2 3 4 = 2432 := by decide +kernel
example : rot 7 1 2 3 4 = 5435 := by decide +kernel
example : rot 2 (rot 1 0 0 0 0) 0 (rot 3 9 9 9 9) 1 = 112219 := by decide +kernel
example : mid 3 0 4 = 12 := by decide +kernel
example : mid 3 5 4 = 62 := by decide +kernel
example : mid (mid 1 1 1) (mid 2 2 2) 7 = 161 := by decide +kernel
example : binom 10 3 = 120 := by decide +kernel
example : binom 12 6 = 924 := by decide +kernel
example : binom 3 10 = 0 := by decide +kernel
example : binom 0 0 = 1 := by decide +kernel
example : ack 0 7 = 8 := by decide +kernel
example : ack 2 5 = 13 := by decide +kernel
example : isEven 0 = true := by decide +kernel
example : isEven 101 = false := by decide +kernel
example : isEven 1000 = true := by decide +kernel
example : mod3 300 = 0 := by decide +kernel
example : mod3 301 = 1 := by decide +kernel
example : mod3 1 = 1 := by decide +kernel
example : (iter (fun x => 2 * x + 1) 10 0) = 1023 := by decide +kernel
example : iter Nat.succ 100 23 = 123 := by decide +kernel
example : iter (iter Nat.succ 3) 4 5 = 17 := by decide +kernel
example : (iter (fun x => x - 7) 5 40) = 5 := by decide +kernel
example : (iterK (fun x => 3 * x) 4 (fun x => x + 1) 5) = 406 := by decide +kernel
example : (iterK (fun x => x + 1) 3 (fun x => x * x) 5) = 64 := by decide +kernel
example : (iterK (fun x => x * x) 2 Nat.pred 3) = 80 := by decide +kernel
example : (sumUpTo (fun i => i * i) 30) = 9455 := by decide +kernel
example : (sumUpTo (fun i => sumUpTo (fun j => i * j) i) 8) = 750 := by decide +kernel
example : (sumUpTo (fun i => sumUpTo (fun i => i) i) 8) = 120 := by decide +kernel
example : nestSum 4 5 = 729 := by decide +kernel
example : collatzSteps 200 27 = 111 := by decide +kernel
example : collatzSteps 5 27 = 5 := by decide +kernel
example : powMod 1000003 64 7 123456789012345678 = 525567 := by decide +kernel
example : powMod 1 10 5 5 = 0 := by decide +kernel
example : powMod 0 10 2 9 = 512 := by decide +kernel
example : isqrtAux 1000 100 0 = 31 := by decide +kernel
example : isqrtAux 1000 10 0 = 10 := by decide +kernel
example : ((digits 10 20 9876543210).foldl (fun a d => a * 11 + d) 0) = 259374245 := by decide +kernel
example : (digits 2 70 (2^64)).length = 65 := by decide +kernel
example : sub' 1000 1 = 999 := by decide +kernel
example : sub' 17 40 = 0 := by decide +kernel
example : sub' 40 17 = 23 := by decide +kernel
example : leb 20 20 = true := by decide +kernel
example : leb 21 20 = false := by decide +kernel
example : minFac 10403 200 2 = 101 := by decide +kernel
example : tri 100 = 5050 := by decide +kernel
example : fact 6 = 720 := rfl
example : fib 12 = 144 := rfl
example : fibAcc 20 0 1 = 6765 := rfl
example : isEven 9 = false := rfl
example : rot 5 1 2 3 4 = 3543 := rfl
example : tri 40 = 820 := rfl
example : binom 6 3 = 20 := rfl
example : fact 6 = 720 := by decide
example : mod3 7 = 1 := by decide
example : leb 5 3 = false := by decide
example : ack 1 5 = 7 := by decide
