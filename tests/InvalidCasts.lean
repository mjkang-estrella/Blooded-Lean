-- Lean gets stuck on each cast, because the sides are not convertible. A
-- machine that forgets types must not go further.
namespace InvalidCasts
axiom three : (3 : Nat) = 4
axiom fin : Fin 3 = Fin 4
axiom int : Nat = Int
axiom lists : [1, 2] = [1, 3]
axiom swap {α β : Type} : (α × β) = (β × α)

def convert {α β : Type} (h : α = β) (x : α) : β := h ▸ x
def size {α : Type} (_ : α) : Nat := 1
def tag (α : Type) (n : Nat) : (_ : Type) × Nat := ⟨α, n⟩
axiom tags : tag Nat 0 = tag Bool 0
axiom types : (Nat, 1) = (Bool, 1)
axiom functions : (fun n : Nat => n) = (fun n => n + 1)

example : (cast fin 2).val = 2 := by decide +kernel
example : (convert fin 2).val = 2 := by decide +kernel
example : convert int 5 = 5 := by decide +kernel
example : (Eq.rec (motive := fun _ _ => Nat) 1 three : Nat) = 1 := by decide +kernel
example : (Eq.rec (motive := fun _ _ => Nat) 1 lists : Nat) = 1 := by decide +kernel
example : (Eq.rec (motive := fun _ _ => Nat) 1 tags : Nat) = 1 := by decide +kernel
example : (Eq.rec (motive := fun _ _ => Nat) 1 types : Nat) = 1 := by decide +kernel
example : (Eq.rec (motive := fun _ _ => Nat) 1 functions : Nat) = 1 := by decide +kernel
example : (cast swap ((1 : Nat), true)).2 = 1 := by decide +kernel
def generic (α β : Type) (h : α = β) (n : Nat) : Nat := (Eq.rec (motive := fun _ _ => Nat) n h : Nat)
example : generic Nat Int int 3 = 3 := by decide +kernel
example : generic (Fin 3) (Fin 4) fin 3 = 3 := by decide +kernel

inductive IsTwo : Nat → Prop | intro : IsTwo 2
axiom isTwo : IsTwo 3
example : (IsTwo.rec (motive := fun _ _ => Nat) 1 isTwo : Nat) = 1 := by decide +kernel
axiom different : HEq (1 : Nat) true
example : (HEq.rec (motive := fun _ _ => Nat) 1 different : Nat) = 1 := by decide +kernel
axiom levels : (ULift.{0} Nat) = (PUnit.{1} × Nat)
example : generic _ _ levels 2 = 2 := by decide +kernel
axiom vectors : ∀ n, BitVec n = BitVec (n + 1)
def shift (n : Nat) (h : BitVec n = BitVec (n + 1)) (x : BitVec n) : Nat := (h ▸ x : BitVec (n + 1)).toNat
example : shift 4 (vectors 4) 3 = 3 := by decide +kernel
example : ∀ n : Fin 3, shift n (vectors n) 0 = 0 := by decide +kernel
end InvalidCasts
