-- Must be rejected. A false Bool computation must not be reported as true.
def alt : List Nat → Bool → Bool | [], b => b | x :: xs, b => alt xs (x % 2 == 0 && !b)
example : alt [1, 2, 4] true = true := by decide +kernel
