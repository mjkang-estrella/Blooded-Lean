-- Must be rejected. A chunked loop must not drop or repeat an iteration at 256. True value: 257.
def count : Nat → Nat → Nat | 0, a => a | n+1, a => count n (a + 1)
set_option maxRecDepth 100000 in
example : count 257 0 = 256 := by decide +kernel
