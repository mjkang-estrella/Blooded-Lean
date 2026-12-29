-- Must be rejected. Recursion through a nested list visits every child. True value: 11.
inductive R where | mk (v : Nat) (kids : List R)
mutual
def R.sum : R → Nat | .mk v ks => v + R.sums ks
def R.sums : List R → Nat | [] => 0 | k :: ks => R.sum k + R.sums ks
end
example : (R.mk 1 [.mk 2 [.mk 3 []], .mk 5 []]).sum = 6 := by decide +kernel
