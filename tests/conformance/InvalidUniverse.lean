prelude
import Init.Prelude
/-! `Nat.gcd` is not defined yet in `Init.Prelude`. This one has a universe parameter, so
    Lean's kernel treats `Nat.gcd.{1}` as an ordinary definition. -/
def Nat.gcd.{u} (a _b : Nat) : Nat := (fun (_ : Sort u) => a) PUnit.{u}
theorem gcd_fst (a b : Nat) : Eq (Nat.gcd.{1} a b) a := rfl
theorem gcd_lit : Eq (Nat.beq (Nat.gcd.{1} 4 6) 2) Bool.true := Eq.refl Bool.true
theorem gcd_neg : Eq (Nat.beq (Nat.gcd.{1} 4 6) 2) Bool.false :=
  congrArg (fun n => Nat.beq n 2) (gcd_fst 4 6)
theorem contradiction : False :=
  Bool.noConfusion (Eq.trans (Eq.symm gcd_neg) gcd_lit)
#print axioms contradiction
