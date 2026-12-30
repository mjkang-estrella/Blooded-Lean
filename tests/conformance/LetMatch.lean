/-! Matches on `let` variables with large values. Lean itself does not compute sums of such
variables, but follows the definition of `Nat.add`. The machine must not count down from the
large number, as it does in shadow mode. `scripts/test.py` has a limit for the steps. -/

def triple (n : Nat) : Nat := n * 3
def p : Nat := let x : Nat := triple 40000; let y : Nat := x + x; match y with | 5 => y | _ => x

theorem a : let x : Nat := triple 40000; let y : Nat := x + x; (match y with | 5 => y | _ => x) = p := by
  intro x y; exact id rfl
theorem b : let x : Nat := triple 40000; let y : Nat := x + x; (match y with | 5 => y | _ => x) = p := by
  intro x y; exact id (Eq.refl p)
theorem c : let x : Nat := triple 2; let y : Nat := x - 1; (match y with | 5 => y | _ => x) = 5 := by
  intro x y; exact id rfl
theorem d (n : Nat) : let x : Nat := n; let y : Nat := x + 1; (match y with | 0 => 7 | k + 1 => k) = n := by
  intro x y; exact id rfl
