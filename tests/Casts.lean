-- Casts that Lean's rule K removes, decided by the values or the shape of both sides.
namespace Casts

-- A dependent function on Fin in the style of vector notation.
def cons {n : Nat} {α : Fin (n + 1) → Type} (x : α 0) (f : ∀ i : Fin n, α i.succ) : ∀ i, α i
  | ⟨0, h⟩ => (congrArg α (Fin.eq_of_val_eq rfl) : α 0 = α ⟨0, h⟩) ▸ x
  | ⟨i + 1, h⟩ => (congrArg α (Fin.eq_of_val_eq rfl) : α (Fin.succ ⟨i, Nat.lt_of_succ_lt_succ h⟩) = α ⟨i + 1, h⟩) ▸ f ⟨i, _⟩
def nil {α : Fin 0 → Type} : ∀ i, α i := fun i => nomatch i
def v : Fin 4 → Nat := cons 3 (cons 1 (cons 4 (cons 1 nil)))
example : (v 0, v 1, v 2, v 3) = (3, 1, 4, 1) := by decide +kernel
example : ∀ i, v i < 5 := by decide +kernel

-- Quotients: both sides are classes of the same element.
def parity : Setoid Nat := ⟨fun a b => a % 2 = b % 2, fun _ => rfl, Eq.symm, Eq.trans⟩
def isEven (q : Quotient parity) : Decidable (q = Quotient.mk parity 0) :=
  Quotient.recOnSubsingleton q fun a =>
    if h : a % 2 = 0 then isTrue (Quotient.sound h) else isFalse fun e => h (Quotient.exact e)
example : @decide _ (isEven (Quotient.mk _ 1234)) = true := by decide +kernel
example : @decide _ (isEven (Quotient.mk _ 77)) = false := by decide +kernel
def listEven (q : Quotient (⟨fun a b : List Nat => a.length % 2 = b.length % 2, fun _ => rfl, Eq.symm, Eq.trans⟩ : Setoid _)) : Bool :=
  q.hrecOn (motive := fun _ => Bool) (fun l => l.length % 2 == 0) fun _ _ h => heq_of_eq (congrArg (· == 0) h)
example : listEven (Quotient.mk _ (List.range 100)) = true := by decide +kernel

-- Structured values that are computed separately on both sides.
def swap (p : Nat × List Nat) : Nat × List Nat := (p.1 + 0, p.2.map (· + 0))
theorem swap_eq (p) : swap p = p := by simp [swap]
def along (F : Nat × List Nat → Type) (p) (x : F p) : F (swap p) := (swap_eq p).symm ▸ x
example : along (fun _ => Nat) (2, [1, 2, 3]) 5 = 5 := by decide +kernel
example : ∀ n : Fin 6, along (fun _ => Nat) (n.val, List.range n) n = n := by decide +kernel
def depth : List (Nat × Bool) → Nat := List.foldr (fun _ n => n + 1) 0
def same (xs ys : List (Nat × Bool)) (h : xs = ys) (F : List (Nat × Bool) → Type) (x : F xs) : F ys := h ▸ x
example : same [(1, true), (2, false)] ((List.range 2).map fun i => (i + 1, i == 0)) (by decide) (fun _ => Nat) 9 = 9 := by
  decide +kernel

-- Casts between types that agree by conversion.
def Alias := Nat
def convert {α β : Type} (h : α = β) (x : α) : β := h ▸ x
example : convert (show Alias = Nat from rfl) (7 : Nat) = 7 := by decide +kernel
example : cast (show Fin (2 + 3) = Fin 5 from rfl) 4 = (4 : Fin 5) := by decide +kernel
example : cast (show (Nat → Fin (3 * 1)) = (Nat → Fin 3) from rfl) (fun _ => 2) 0 = (2 : Fin 3) := by decide +kernel
def width : Nat → Nat | 0 => 8 | n + 1 => width n
example : (cast (show BitVec (width 20) = BitVec 8 from rfl) 200#(width 20)).toNat = 200 := by decide +kernel
example : ((5#8).cast (show 8 = width 3 from rfl)).toNat = 5 := by decide +kernel

example : ∀ n : Fin 20, ((5#8).cast (show 8 = width n from by rcases n with ⟨n, h⟩; induction n <;> simp_all [width]; omega)).toNat = 5 := by
  decide +kernel
def widen (n : Nat) (h : BitVec 8 = BitVec (width n)) (x : BitVec 8) : Nat := (h ▸ x : BitVec (width n)).toNat
theorem width_eq : ∀ n, BitVec 8 = BitVec (width n) | 0 => rfl | n + 1 => width_eq n
example : ∀ n : Fin 20, widen n (width_eq n) 9 = 9 := by decide +kernel

-- Other propositions with rule K.
inductive IsTwo : Nat → Prop | intro : IsTwo 2
noncomputable def useTwo {n : Nat} (h : IsTwo n) (x : Fin n) : Nat := IsTwo.rec (motive := fun n _ => Fin n → Nat) (fun x => x.val + 10) h x
example : useTwo (n := 1 + 1) .intro 1 = 11 := by decide +kernel
example : ∀ x : Fin 2, useTwo .intro x < 12 := by decide +kernel
example : (True.rec (motive := fun _ => Nat) 4 trivial) = 4 := by decide +kernel
example : (HEq.rec (motive := fun {β} (_ : β) _ => Nat) 6 (HEq.refl [1, 2]) : Nat) = 6 := by decide +kernel
noncomputable def hcast {α β : Type} {a : α} {b : β} (h : HEq a b) (x : Nat) : Nat := HEq.rec (motive := fun _ _ => Nat) x h
example : hcast (HEq.refl (3 + 4)) 8 = 8 := by decide +kernel

-- One definition at two universe levels.
def pick.{u} (_ : Type u) (n : Nat) : Nat := (cast (rfl : (PUnit.{u + 1} → Nat) = (PUnit.{u + 1} → Nat)) fun _ => n) ⟨⟩
example : pick.{0} Nat 3 + pick.{1} Type 4 = 7 := by decide +kernel

-- Long literals are split into local definitions by the elaborator.
def long : List Nat := [
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40]
example : long.foldl (· + ·) 0 = 6560 := by decide +kernel
example : long.length = 320 := by decide +kernel
end Casts
