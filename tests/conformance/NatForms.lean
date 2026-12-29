-- Interplay of literals, Nat.zero, Nat.succ, OfNat and unevaluated arithmetic in scrutinee position.
set_option linter.unusedVariables false
def viaCases (n : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) n 1000 (fun m => m)
def shape : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | n+3 => n
def halve : Nat → Nat
  | 0 => 0 | 1 => 0 | n+2 => halve n + 1
def isZ : Nat → Bool | 0 => true | _ => false
def both : Nat → Nat → Bool
  | 0, 0 => true | n+1, m+1 => both n m | _, _ => false
example : Nat.zero = 0 := by decide +kernel
example : Nat.succ Nat.zero = 1 := by decide +kernel
example : Nat.succ (Nat.succ (Nat.succ Nat.zero)) = 3 := by decide +kernel
example : Nat.succ (Nat.succ 5) = 7 := by decide +kernel
example : Nat.succ (2^64 - 1) = 18446744073709551616 := by decide +kernel
example : Nat.succ (Nat.succ (2^64 - 2)) = 18446744073709551616 := by decide +kernel
example : Nat.succ (Nat.succ (Nat.pred (2^3000))) - 2^3000 = 1 := by decide +kernel
example : Nat.pred Nat.zero = 0 := by decide +kernel
example : Nat.pred (Nat.succ Nat.zero) = 0 := by decide +kernel
example : Nat.add Nat.zero Nat.zero = 0 := by decide +kernel
example : Nat.add (Nat.succ Nat.zero) (Nat.succ 3) = 5 := by decide +kernel
example : Nat.mul (Nat.succ (Nat.succ Nat.zero)) (2^63) = 18446744073709551616 := by decide +kernel
example : Nat.sub (Nat.succ Nat.zero) 2 = 0 := by decide +kernel
example : Nat.pow (Nat.succ 1) (Nat.succ (Nat.succ 62)) = 18446744073709551616 := by decide +kernel
example : Nat.beq Nat.zero 0 = true := by decide +kernel
example : Nat.beq 0 Nat.zero = true := by decide +kernel
example : Nat.beq (Nat.succ 4) 5 = true := by decide +kernel
example : Nat.beq (Nat.succ 4) (Nat.succ (Nat.succ 3)) = true := by decide +kernel
example : Nat.ble (Nat.succ Nat.zero) Nat.zero = false := by decide +kernel
example : Nat.gcd Nat.zero (Nat.succ 8) = 9 := by decide +kernel
example : Nat.div 9 Nat.zero = 0 := by decide +kernel
example : Nat.mod 9 Nat.zero = 9 := by decide +kernel
example : Nat.log2 Nat.zero = 0 := by decide +kernel
example : Nat.log2 (Nat.succ (2^64 - 1)) = 64 := by decide +kernel
example : viaCases 0 = 1000 := by decide +kernel
example : viaCases Nat.zero = 1000 := by decide +kernel
example : viaCases (Nat.succ Nat.zero) = 0 := by decide +kernel
example : viaCases 1 = 0 := by decide +kernel
example : viaCases (2^31) = 2147483647 := by decide +kernel
example : viaCases (2^32) = 4294967295 := by decide +kernel
example : viaCases (2^62) = 4611686018427387903 := by decide +kernel
example : viaCases (2^63) = 9223372036854775807 := by decide +kernel
example : viaCases (2^64) = 18446744073709551615 := by decide +kernel
example : viaCases (2^64 + 1) = 18446744073709551616 := by decide +kernel
example : viaCases (2^2000) + 1 - 2^2000 = 0 := by decide +kernel
example : viaCases (3 - 5) = 1000 := by decide +kernel
example : viaCases (2^64 % 2^64) = 1000 := by decide +kernel
example : viaCases (Nat.log2 1) = 1000 := by decide +kernel
example : viaCases (viaCases 1) = 1000 := by decide +kernel
example : viaCases (viaCases (viaCases 0)) = 998 := by decide +kernel
example : shape 0 = 1 := by decide +kernel
example : shape 1 = 2 := by decide +kernel
example : shape 2 = 3 := by decide +kernel
example : shape 3 = 0 := by decide +kernel
example : shape Nat.zero.succ.succ = 3 := by decide +kernel
example : shape Nat.zero.succ.succ.succ.succ = 1 := by decide +kernel
example : shape (2^64) = 18446744073709551613 := by decide +kernel
example : shape (2^64 + 2) = 18446744073709551615 := by decide +kernel
example : shape (2^63 + 2^63 + 3) = 18446744073709551616 := by decide +kernel
example : shape (5 - 3) = 3 := by decide +kernel
example : shape (Nat.succ (10 / 10)) = 3 := by decide +kernel
example : shape (Nat.succ (Nat.succ (Nat.succ (2^64)))) = 18446744073709551616 := by decide +kernel
example : halve 101 = 50 := by decide +kernel
example : halve (Nat.succ (Nat.succ 9)) = 5 := by decide +kernel
example : isZ (7 - 7) = true := by decide +kernel
example : isZ (7 / 8) = true := by decide +kernel
example : (isZ (2^64 >>> 65)) = true := by decide +kernel
example : (isZ (2^64 >>> 64)) = false := by decide +kernel
example : both 40 40 = true := by decide +kernel
example : both 40 (Nat.succ 39) = true := by decide +kernel
example : both 40 41 = false := by decide +kernel
example : (nat_lit 7) = 7 := by decide +kernel
example : @OfNat.ofNat Nat (nat_lit 7) (instOfNatNat 7) = 7 := by decide +kernel
example : @OfNat.ofNat Nat 7 ⟨nat_lit 8⟩ = 8 := by decide +kernel
example : (0x10 + 0b11 + 0o17 : Nat) = 34 := by decide +kernel
example : ((5 : Fin 9) : Nat) = 5 := by decide +kernel
example : ((Nat.succ <| Nat.succ <| (Nat.succ 2) * (Nat.succ 3))) = 14 := by decide +kernel
example : (Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ r => r.succ.succ) (Nat.succ (Nat.succ 1))) = 6 := by decide +kernel
example : (Nat.rec (motive := fun _ => Nat) (2^64) (fun n _ => n) (2^64)) = 18446744073709551615 := by decide +kernel
example : (Nat.rec (motive := fun _ => Nat) 5 (fun n r => if n % 2 = 0 then n else r) (2^64 + 1)) = 18446744073709551616 := by decide +kernel
example : List.length [Nat.zero, Nat.succ 0] = 2 := by decide +kernel
example : ([Nat.zero, Nat.succ 0] == [0, 1]) = true := by decide +kernel
example : (decide ([Nat.zero, Nat.succ 0] = [0, 1])) = true := by decide +kernel
example : (decide (Nat.succ (2^64 - 1) = 2^64)) = true := by decide +kernel
example : (Nat.toDigits 10 (Nat.succ 9)).length = 2 := by decide +kernel
example : (Nat.zero, Nat.succ Nat.zero).1 = 0 := by decide +kernel
example : @Fin.val (Nat.succ Nat.zero) ⟨Nat.zero, Nat.zero_lt_succ _⟩ = 0 := by decide +kernel
example : Nat.succ (Nat.succ 5) = 7 := rfl
example : viaCases (2^10) = 1023 := rfl
example : shape Nat.zero.succ.succ = 3 := rfl
example : viaCases (3 - 5) = 1000 := by decide
example : both 4 4 = true := by decide
example : (Nat.zero, 1) = (0, Nat.succ Nat.zero) := rfl
example : Nat.succ (2^64 - 1) = 18446744073709551616 := rfl
example : (2^64).pred = 0xFFFFFFFFFFFFFFFF := rfl
