-- Must be rejected. A cached value of `b` applied to one argument must not be reused for another. True value: 23.
def sum : List Nat → Nat | [] => 0 | x :: xs => x + sum xs
example : (let a := sum [4, 6]; let b := fun k => a + k; b 1 + b 2) = 22 := by decide +kernel
