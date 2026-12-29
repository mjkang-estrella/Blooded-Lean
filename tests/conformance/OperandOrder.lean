/-! Lean evaluates the first operand first and stops if it is stuck. The second
one would take too long. -/
opaque secret : Nat
def count : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => count n (a+1)
theorem land : secret &&& (count 30000000000 0 >>> 3) = id secret &&& (count 30000000000 0 >>> 3) := by rfl
theorem mod : secret % count 30000000000 0 = id secret % count 30000000000 0 := by rfl
theorem mul : (secret + 1) * count 30000000000 0 = (id secret + 1) * count 30000000000 0 := by rfl
/-! A cast in each step of a loop. Lean does not compute the indices. -/
def long : Nat → (n : Nat) → n ≤ n + 1 → Nat
  | 0, a, _ => a
  | n+1, a, _ => long n ((a*3+1) % 1000003) (Nat.le_succ _)
theorem h1 (n : Nat) : n ≤ n + 1 := Nat.le_succ _
theorem h2 (n : Nat) : n ≤ n + 1 := Nat.le_add_right _ _
theorem same (n : Nat) : long 250000 n (h1 n) = long 250000 n (h2 n) := rfl
noncomputable def moved (n : Nat) : Nat := @Eq.rec Nat (long 250000 n (h1 n)) (fun _ _ => Nat) 5 (long 250000 n (h2 n)) (same n)
noncomputable def loop : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => loop n (a + moved n)
theorem t : loop 1000 0 = 5000 := by decide +kernel
