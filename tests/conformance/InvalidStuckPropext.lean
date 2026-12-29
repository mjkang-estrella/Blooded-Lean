-- Must be rejected. The kernel must get stuck, so the message is "did not reduce to `isTrue` or `isFalse`" instead of "is false". The types differ and the equation comes from propext.
def F (p : Prop) : Type := { _n : Nat // p }
theorem tt : (True ∧ True) = True := propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
example : (cast (congrArg F tt) (⟨5, trivial, trivial⟩ : F (True ∧ True)) : F True).val = 5 := by decide +kernel
