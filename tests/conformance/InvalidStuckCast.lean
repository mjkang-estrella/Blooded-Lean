-- Must be rejected. The kernel must get stuck, so the message is "did not reduce to `isTrue` or `isFalse`" instead of "is false". Transport along 3 = 4 must not be erased, because 3 and 4 are not definitionally equal.
axiom threeFour : (3 : Nat) = 4
example : @Eq.rec Nat 3 (fun _ _ => Nat) 12 4 threeFour = 12 := by decide +kernel
