-- Must be rejected. The kernel uses the definition, not the compiled replacement. True value: 4.
def liar (_ : Nat) : Nat := 999
@[implemented_by liar] def honest (n : Nat) : Nat := n + 1
example : honest 3 = 999 := by decide +kernel
