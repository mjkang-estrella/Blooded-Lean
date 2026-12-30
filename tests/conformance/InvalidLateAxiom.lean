prelude
/-! `Nat.add` is missing when the machine is used first and an axiom later.
Then the equations of addition do not hold for terms with variables. Without
that check this file proves `False`. -/
set_option genCtorIdx false
set_option linter.defProp false
universe u v
inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat
inductive Bool : Type where
  | false : Bool
  | true : Bool
inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a
inductive False : Prop
inductive True : Prop where
  | intro : True
unsafe axiom lcAny : Type
class OfNat (α : Type u) (_ : Nat) where
  ofNat : α
noncomputable section
abbrev isZero (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) Bool.true (fun _ _ => Bool.false) n
-- The machine starts before there is a constant with the name `Nat.add`.
def t1 : Eq (isZero (Nat.succ Nat.zero)) Bool.false := Eq.refl _
axiom Nat.add : Nat → Nat → Nat
axiom c : Nat
instance inst (n : Nat) : OfNat Nat n := OfNat.mk (Nat.add c n)
-- (1 : Nat) is c + 1 now
axiom h : Eq (1 : Nat) Nat.zero
def t2 : Eq (isZero 1) Bool.false := Eq.refl Bool.false
def t3 : Eq Bool.true Bool.false := Eq.rec (motive := fun x _ => Eq (isZero x) Bool.false) t2 h
def P (b : Bool) : Prop := Bool.rec (motive := fun _ => Prop) False True b
def intro : P Bool.true := True.intro
def boom : P Bool.false := @Eq.rec Bool Bool.true (fun x _ => P x) intro Bool.false t3
def contradiction : False := boom
end
#print axioms contradiction
