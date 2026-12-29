/-! The index in the type of a constructor mentions the universe parameters of
the inductive type. A cast between two of its instances is no conversion. -/

inductive Two.{u} : Type | a (h : Nonempty PUnit.{u+1}) | b
def isA.{u} : Two.{u} → Bool | .a _ => true | .b => false
inductive Lev.{u} : Type → Prop | mk : Lev Two.{u}
-- Consistent: the two types are equal and the cast swaps the constructors.
axiom swapped.{u} : ∃ h : Lev.{u+1} Two.{u}, isA.{u} (Lev.rec.{1,u+1} (motive := fun T _ => T) (Two.a.{u+1} ⟨⟨⟩⟩) h) = false
theorem lev.{u} : Lev.{u+1} Two.{u} := swapped.elim fun h _ => h
theorem no.{u} : isA.{u} (Lev.rec.{1,u+1} (motive := fun T _ => T) (Two.a.{u+1} ⟨⟨⟩⟩) lev.{u}) = false := swapped.elim fun _ e => e
theorem yes.{u} : isA.{u} (Lev.rec.{1,u+1} (motive := fun T _ => T) (Two.a.{u+1} ⟨⟨⟩⟩) lev.{u}) = true := by decide +kernel
theorem contradiction : False := Bool.noConfusion (yes.{0}.symm.trans no.{0})

-- The same with matching levels is a conversion.
theorem lev'.{u} : Lev.{u} Two.{u} := .mk
theorem same.{u} : isA.{u} (Lev.rec.{1,u} (motive := fun T _ => T) (Two.a.{u} ⟨⟨⟩⟩) lev'.{u}) = true := by decide +kernel
