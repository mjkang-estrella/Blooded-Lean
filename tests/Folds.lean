def sum (n : Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun i s => s + i) n
example : sum 0 = 0 := by decide +kernel
example : sum 8 = 28 := by decide +kernel
example : sum 257 = 32896 := by decide +kernel
example : sum 258 = 33153 := by decide +kernel

-- Nonstandard addition must not be compiled as Nat.add.
def custom (n : Nat) := Nat.rec (motive := fun _ => Nat) 3
  (fun i acc => @HAdd.hAdd Nat Nat Nat ⟨fun a b => a + b + 1⟩ acc i) n
example : custom 40 = 823 := by decide +kernel

-- Overflow after a successful chunk. Re-evaluate from the original seed.
def large (n : Nat) := Nat.rec (motive := fun _ => Nat) 2147483388 (fun _ acc => Nat.succ acc) n
example : large 300 = 2147483688 := by decide +kernel
