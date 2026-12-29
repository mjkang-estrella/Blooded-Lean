-- Must be rejected. Mutual recursors carry the minor premises of the whole block. True value: 107.
mutual
inductive E where | zero | succ (o : O)
inductive O where | succ (e : E)
end
example : @O.rec (fun _ => Nat) (fun _ => Nat) 7 (fun _ ih => 2 * ih) (fun _ ih => ih + 100) (.succ .zero) = 14 := by decide +kernel
