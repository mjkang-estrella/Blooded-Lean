/-! A miss in the table of calls looks for suspended arguments that are recorded. Here none
is, at any of the many calls, so this search must stay short. -/
set_option maxRecDepth 100000
set_option linter.all false
def g : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, x0, x1, x2, x3, x4, x5, x6, x7 => x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
  | n+1, x0, x1, x2, x3, x4, x5, x6, x7 => g n x1 x2 x3 x4 x5 x6 x7 x0
def f0 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, x0, x1, x2, x3, x4, x5, x6, x7 => 0
  | n+1, x0, x1, x2, x3, x4, x5, x6, x7 => f0 n (g 1 x0 x1 x2 x3 x4 x5 x6 x7) (g 2 x1 x2 x3 x4 x5 x6 x7 x0) (g 3 x2 x3 x4 x5 x6 x7 x0 x1) (g 1 x3 x4 x5 x6 x7 x0 x1 x2) (g 2 x4 x5 x6 x7 x0 x1 x2 x3) (g 3 x5 x6 x7 x0 x1 x2 x3 x4) (g 1 x6 x7 x0 x1 x2 x3 x4 x5) (g 2 x7 x0 x1 x2 x3 x4 x5 x6) + 1
example : f0 15500 0 1 2 3 4 5 6 7 = 15500 := by decide +kernel
example : f0 15600 0 1 2 3 4 5 6 7 = 15600 := by decide +kernel
example : f0 15700 0 1 2 3 4 5 6 7 = 15700 := by decide +kernel
example : f0 15800 0 1 2 3 4 5 6 7 = 15800 := by decide +kernel
example : f0 15900 0 1 2 3 4 5 6 7 = 15900 := by decide +kernel
example : f0 16000 0 1 2 3 4 5 6 7 = 16000 := by decide +kernel
