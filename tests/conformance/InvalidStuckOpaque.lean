-- Must be rejected. The kernel must get stuck, so the message is "did not reduce to `isTrue` or `isFalse`" instead of "is false". The value of an opaque constant is not visible, although the statement would hold for it.
opaque five : Nat := 5
example : five = 5 := by decide +kernel
