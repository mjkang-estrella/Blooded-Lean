-- Must be rejected. The kernel must get stuck, so the message is "did not reduce to `isTrue` or `isFalse`" instead of "is false". A Nat cast to Bool is not a Bool constructor.
axiom natBool : Nat = Bool
example : cond (cast natBool (1 : Nat)) 5 5 = 5 := by decide +kernel
