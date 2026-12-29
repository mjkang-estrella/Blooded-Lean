-- Iteration counts from 0 to 100000 around likely batch limits.
set_option linter.unusedVariables false
def sumTo : Nat → Nat
  | 0 => 0
  | n+1 => (n + 1) + sumTo n
def loop : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => loop n (a + n)
def lcg : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => lcg n ((s * 1103515245 + 12345) % 2147483648)
def lcg64 : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => lcg64 n ((s * 6364136223846793005 + 1442695040888963407) % 2^64)
def two : Nat → Nat → Nat → Nat
  | 0, a, b => a * 1000003 + b
  | n+1, a, b => two n (b % 1000) (a + n)
def evenB : Nat → Bool
  | 0 => true
  | n+1 => !evenB n
def countPrimes (n : Nat) : Nat :=
  let rec noDiv (m : Nat) : Nat → Bool
    | 0 => true | 1 => true
    | k+2 => m % (k+2) != 0 && noDiv m (k+1)
  let rec go : Nat → Nat → Nat
    | 0, c => c
    | k+1, c => go k (if 2 ≤ k + 1 && noDiv (k+1) k then c + 1 else c)
  go n 0
def grow : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => grow n (3 * a + 1)
def nest (a b : Nat) : Nat := @Nat.rec (fun _ => Nat) 0 (fun i r => @Nat.rec (fun _ => Nat) r (fun j s => s + i * j) b) a
def build : Nat → List Nat → List Nat
  | 0, l => l
  | n+1, l => build n (n :: l)
def lsum : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => lsum xs (a + x)
example : sumTo 0 = 0 := by decide +kernel
example : sumTo 1 = 1 := by decide +kernel
example : sumTo 7 = 28 := by decide +kernel
example : sumTo 8 = 36 := by decide +kernel
example : sumTo 9 = 45 := by decide +kernel
example : sumTo 255 = 32640 := by decide +kernel
example : sumTo 256 = 32896 := by decide +kernel
example : sumTo 257 = 33153 := by decide +kernel
example : sumTo 1023 = 523776 := by decide +kernel
example : sumTo 2049 = 2100225 := by decide +kernel
example : loop 0 9 = 9 := by decide +kernel
example : loop 1 9 = 9 := by decide +kernel
example : loop 256 9 = 32649 := by decide +kernel
example : loop 511 9 = 130314 := by decide +kernel
example : loop 513 9 = 131337 := by decide +kernel
example : loop 3001 9 = 4501509 := by decide +kernel
example : loop 2049 (2^64) = 18446744073711649792 := by decide +kernel
example : loop 2049 (2^62 - 1000) = 4611686018429485080 := by decide +kernel
example : lcg 1025 42 = 203885083 := by decide +kernel
example : two 1025 1 2 = 146001095 := by decide +kernel
example : nest 20 20 = 36100 := by decide +kernel
example : nest 3 500 = 374250 := by decide +kernel
example : nest 500 3 = 374250 := by decide +kernel
example : lcg 1000 42 = 1363713826 := by decide +kernel
example : lcg64 1025 42 = 159969735494795953 := by decide +kernel
example : evenB 255 = false := by decide +kernel
example : evenB 256 = true := by decide +kernel
example : evenB 301 = false := by decide +kernel
example : countPrimes 60 = 17 := by decide +kernel
example : grow 40 1 = 18236498188585393201 := by decide +kernel
example : grow 500 1 % 1000000007 = 837195497 := by decide +kernel
example : nest 0 5 = 0 := by decide +kernel
example : nest 5 0 = 0 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) (2^31 - 300) (fun _ r => r + 1) 600) = 2147483948 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) (2^62 - 300) (fun _ r => r + 1) 600) = 4611686018427388204 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) (2^63 - 300) (fun _ r => Nat.succ r) 600) = 9223372036854776108 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) (2^64 - 300) (fun _ r => r + 1) 600) = 18446744073709551916 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) (2^64 + 300) (fun _ r => r - 1) 600) = 18446744073709551316 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 300 (fun _ r => r - 1) 600) = 0 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 1 (fun _ r => r * 2) 1000 >>> 990) = 1024 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) (2^1000) (fun _ r => r / 2) 990) = 1024 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 0 (fun i r => r ^^^ (i * 2654435761 % 2^32)) 5000) = 474637696 := by decide +kernel
example : (@Nat.rec (fun _ => Bool) true (fun i r => (i % 3 == 0) != r) 400) = true := by decide +kernel
example : ((@Nat.rec (fun _ => Nat × Nat) (0, 1) (fun _ p => (p.2, (p.1 + p.2) % 1000007)) 5000).1) = 797124 := by decide +kernel
example : lsum (build 1500 []) 0 = 1124250 := by decide +kernel
example : (build 1000 []).length = 1000 := by decide +kernel
example : (List.range 1500).foldl (· + ·) 0 = 1124250 := by decide +kernel
example : (List.range 1000).foldr (· + ·) 0 = 499500 := by decide +kernel
example : (((List.range 1000).filter (fun x => x % 7 == 3)).length) = 143 := by decide +kernel
example : (List.replicate 2000 5).foldl (· + ·) 1 = 10001 := by decide +kernel
example : (Nat.fold 300 (fun i _ a => a + i) 0) = 44850 := by decide +kernel
example : Nat.repeat (· + 3) 1000 1 = 3001 := by decide +kernel
example : (Nat.all 257 (fun i _ => decide (i < 257))) = true := by decide +kernel
example : (Nat.any 257 (fun i _ => i == 256)) = true := by decide +kernel
example : (Nat.repeat (fun x => x * 5 % 10007) 1000 1) = 5801 := by decide +kernel
example : (decide (∀ x < 300, x * x < 90000)) = true := by decide +kernel
example : (decide (∀ i : Fin 300, i.val < 300)) = true := by decide +kernel
example : ((Fin.foldl 500 (fun a i => a + i.val) 0)) = 124750 := by decide +kernel
example : loop 300 9 = 44859 := rfl
example : evenB 100 = true := rfl
example : loop 60 9 = 1779 := by decide
