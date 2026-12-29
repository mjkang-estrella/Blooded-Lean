-- Longer loops, up to 100000 evaluated steps, and huge counts whose step ignores the accumulator.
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
example : (@Nat.rec (fun _ => Nat) 0 (fun _ r => Nat.succ r) 100000) = 100000 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 0 (fun i r => r + i) 20000) = 199990000 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 1 (fun i r => i) 100000) = 99999 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun _ r => r) 300) = 5 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 7 (fun _ _ => 9) 1000000000000) = 9 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 300 (fun _ r => Nat.pred r) 257) = 43 := by decide +kernel
example : loop 4095 (2^62 - 1000) = 4611686018435769369 := by decide +kernel
example : loop 4096 (2^64) = 18446744073717938176 := by decide +kernel
example : lcg 4097 42 = 864091675 := by decide +kernel
example : lcg64 2049 42 = 10712496287972304561 := by decide +kernel
example : two 4095 1 2 = 211000890 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 0 (fun i r => r + i * i) 10000) = 333283335000 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 1 (fun i r => (r * 3 + i) % 65537) 10000) = 2993 := by decide +kernel
example : nest 40 40 = 608400 := by decide +kernel
example : nest 3 1025 = 1574400 := by decide +kernel
example : nest 1025 3 = 1574400 := by decide +kernel
example : sumTo 4096 = 8390656 := by decide +kernel
example : sumTo 4097 = 8394753 := by decide +kernel
example : lsum (List.range 4096) 0 = 8386560 := by decide +kernel
example : lsum (List.replicate 2049 3) 0 = 6147 := by decide +kernel
example : ((build 1025 []).foldl (fun a x => (a * 7 + x) % 10007) 0) = 835 := by decide +kernel
example : grow 4096 1 % 1000000007 = 177541107 := by decide +kernel
example : evenB 512 = true := by decide +kernel
example : evenB 777 = false := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 1 (fun i _ => i * 2 + 1) 65536) = 131071 := by decide +kernel
example : (@Nat.rec (fun _ => Nat → Nat) (fun a => a) (fun i r a => r ((a * 5 + i) % 1009)) 1000 1) = 968 := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 2147483391 (fun _ r => r + 1) 257) = 2147483648 := by decide +kernel
