-- Must be rejected. Large literal patterns compare all bits. True value: 0.
def f : Nat → Nat | 4294967296 => 9 | n => n % 10
example : f 0 = 9 := by decide +kernel
