/-! Terms that the machine leaves to the kernel must not cost much more than there. -/
set_option maxRecDepth 1000000
inductive T : Prop | mk
noncomputable def tick (h : T) (n : Nat) : Nat := T.rec (motive := fun _ => Nat) n h
def step (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
noncomputable def next (x : Nat) : Nat := Nat.rec x (fun _ y => step y) 40
noncomputable def loop : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => if next x < 2147483648 then (if tick T.mk n = n + 5 then false else loop n (next x)) else false
example : loop 1000 0 = true := by decide +kernel

namespace Divisor
opaque secret : Nat
def f : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => f n (a+1)
theorem mod_ok : secret % f (1500000000 + 1500000000) 0 = secret % f 3000000000 0 := by rfl
end Divisor

namespace Cast
def f : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => f n (a+1)
theorem idx : f (1500000000 + 1500000000) 0 = f 3000000000 0 := congrArg (f · 0) (by decide)
noncomputable def g : Nat := @Eq.rec Nat (f (1500000000 + 1500000000) 0) (fun _ _ => Nat) 5 (f 3000000000 0) idx
theorem cast_ok : g = 5 := by decide +kernel
end Cast
