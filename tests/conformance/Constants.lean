-- Kinds of constants: irreducible, private, extern, implemented_by, name clashes with Nat and Bool, axioms in proofs.
set_option linter.unusedVariables false
@[irreducible] def irr (n : Nat) : Nat := n * 3
@[reducible] def red (n : Nat) : Nat := n * 3 + 1
abbrev abb : Nat := 12
private def priv (n : Nat) : Nat := irr n + red n
noncomputable def nonc (n : Nat) : Nat := priv n + 1
@[inline] def inl (n : Nat) : Nat := n + n
@[noinline] def noi (n : Nat) : Nat := n + n + 1
-- Compiled code disagrees with the definition. The kernel only knows the definition.
def liar (_ : Nat) : Nat := 999
@[implemented_by liar] def honest (n : Nat) : Nat := n + 1
@[extern "no_such_symbol"] def ext (n : Nat) : Nat := n * n
@[implemented_by liar] def honestRec : Nat → Nat | 0 => 0 | n+1 => honestRec n + 2
instance inst5 : Inhabited Nat := ⟨5⟩
theorem thm : 3 < 5 := by decide
theorem thmAx : (True ∧ True) = True := propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
axiom someAx : 3 < 5
opaque hidden : Nat
opaque hiddenFn : Nat → Nat
opaque hiddenProof : 3 < 5 := by decide
unsafe def unsafeFn (n : Nat) : Nat := n
example : irr 5 = 15 := by decide +kernel
example : red 5 = 16 := by decide +kernel
example : abb = 12 := by decide +kernel
example : priv 5 = 31 := by decide +kernel
example : nonc 5 = 32 := by decide +kernel
example : inl 4 + noi 4 = 17 := by decide +kernel
example : honest 3 = 4 := by decide +kernel
example : honestRec 10 = 20 := by decide +kernel
example : ext 12 = 144 := by decide +kernel
example : (default : Nat) = 5 := by decide +kernel
example : @default Nat instInhabitedNat = 0 := by decide +kernel
example : (⟨3, thm⟩ : Fin 5).val = 3 := by decide +kernel
example : (⟨3, someAx⟩ : Fin 5).val = 3 := by decide +kernel
example : (⟨3, hiddenProof⟩ : Fin 5).val = 3 := by decide +kernel
example : ((⟨3, thmAx⟩ : { _n : Nat // (True ∧ True) = True }).val) = 3 := by decide +kernel
example : ((if h : 3 < 5 then (⟨3, h⟩ : Fin 5).val else hidden)) = 3 := by decide +kernel
-- Opaque constants that are dropped, or compared through eta and defeq but never evaluated.
example : ((fun _ => 4) hidden) = 4 := by decide +kernel
example : (4, hidden).1 = 4 := by decide +kernel
example : ((fun f : Nat → Nat => 5) hiddenFn) = 5 := by decide +kernel
example : [hidden, hidden, hiddenFn 3].length = 3 := by decide +kernel
example : (if [hidden].isEmpty then hidden else 8) = 8 := by decide +kernel
example : (some hidden).isSome = true := by decide +kernel
example : (@Nat.rec (fun _ => Nat) 5 (fun _ r => r + 1) ([hidden, hidden].length)) = 7 := by decide +kernel
example : ((match (Nat.succ hidden) with | 0 => 1 | _+1 => 2)) = 2 := by decide +kernel
example : (Nat.casesOn (motive := fun _ => Nat) (Nat.succ hidden) 3 (fun _ => 4)) = 4 := by decide +kernel
example : (Nat.casesOn (motive := fun _ => Nat) (hidden + 1) 3 (fun _ => 4)) = 4 := by decide +kernel
example : (Nat.casesOn (motive := fun _ => Nat) (hidden + 7) 3 (fun m => Nat.casesOn (motive := fun _ => Nat) (m + 1) 5 (fun _ => 6))) = 6 := by decide +kernel
example : (Nat.rec (motive := fun _ => Nat) 3 (fun _ _ => 4) (hidden + 2)) = 4 := by decide +kernel
example : (((hidden :: [1, 2]).map (fun _ => 1)).foldl (· + ·) 0) = 3 := by decide +kernel
-- Constants whose names clash with kernel primitives.
namespace My
inductive Nat where | zero | succ (n : My.Nat) deriving DecidableEq
def Nat.add (a b : My.Nat) : My.Nat := match b with | .zero => a | .succ _ => .zero
def Nat.toNat : My.Nat → _root_.Nat | .zero => 0 | .succ n => n.toNat + 1
inductive Bool where | true | false
def Bool.num : My.Bool → _root_.Nat | .true => 10 | .false => 20
inductive List (α : Type) where | cons (a : α) (l : List α) | nil
def List.length : My.List α → _root_.Nat | .nil => 100 | .cons _ l => length l + 1
structure Prod where (snd fst : _root_.Nat)
end My
def Nat.add' (a b : Nat) : Nat := a * 10 + b
def Foo.Nat.sub (a b : Nat) : Nat := b - a
namespace Shadow
def Nat.mul (a b : Nat) : Nat := a + b
def Nat.succ (n : Nat) : Nat := n + 2
def ite (c : Bool) (a b : Nat) : Nat := cond c b a
example : Nat.mul 5 6 = 11 := by decide +kernel
example : Nat.succ 5 = 7 := by decide +kernel
example : _root_.Nat.succ 5 = 6 := by decide +kernel
example : ite true 5 6 = 6 := by decide +kernel
end Shadow
example : (My.Nat.add (.succ (.succ .zero)) (.succ .zero)).toNat = 0 := by decide +kernel
example : (My.Nat.succ (.succ .zero)).toNat = 2 := by decide +kernel
example : (@My.Nat.rec (fun _ => Nat) 5 (fun _ r => r * 2) (.succ (.succ .zero))) = 20 := by decide +kernel
example : My.Bool.true.num = 10 := by decide +kernel
example : (@My.Bool.rec (fun _ => Nat) 1 2 .true) = 1 := by decide +kernel
example : (@Bool.rec (fun _ => Nat) 1 2 true) = 2 := by decide +kernel
example : (My.List.cons 1 (.cons 2 .nil)).length = 102 := by decide +kernel
example : (@My.List.rec Nat (fun _ => Nat) (fun a _ r => a + 10 * r) 7 (.cons 1 (.cons 2 .nil))) = 721 := by decide +kernel
example : (My.Prod.mk 1 2).fst = 2 := by decide +kernel
example : (My.Prod.mk 1 2).1 = 1 := by decide +kernel
example : (decide (My.Nat.succ .zero = .succ .zero)) = true := by decide +kernel
example : (decide (My.Nat.succ .zero = .zero)) = false := by decide +kernel
example : Nat.add' 3 4 = 34 := by decide +kernel
example : Foo.Nat.sub 3 4 = 1 := by decide +kernel
example : ((My.Nat.succ .zero).ctorIdx) = 1 := by decide +kernel
-- Lean.reduceNat asks the kernel to run compiled code, which here differs from the definition.
def divergent : Nat := honest 3
def divergentB : Bool := Nat.beq (honest 3) 4
set_option linter.deprecated false in
example : Lean.reduceNat divergent = 999 := by decide +kernel
example : divergent = 4 := by decide +kernel
set_option linter.deprecated false in
example : Lean.reduceBool divergentB = false := by decide +kernel
example : divergentB = true := by decide +kernel
-- mdata, type ascriptions, show, inferInstance and noncomputable wrappers.
example : (show Nat from (5 : Nat)) = 5 := by decide +kernel
example : id (id 5) = 5 := by decide +kernel
example : (inferInstance : Inhabited Nat).default = 5 := by decide +kernel
example : ((optParam Nat 5 |> fun _ => 3)) = 3 := by decide +kernel
example : (inferInstance : Add Nat).add 3 4 = 7 := by decide +kernel
example : honest 3 = 4 := rfl
example : red 5 = 16 := rfl
example : (⟨3, someAx⟩ : Fin 5).val = 3 := rfl
example : (4, hidden).1 = 4 := by decide
example : honestRec 3 = 6 := by decide
example : irr 5 = 15 := by decide +kernel
example (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = ⟨3, someAx⟩ := rfl
