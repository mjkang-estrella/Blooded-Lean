-- Universe polymorphism: one constant at several levels, large types as data, lifting.
set_option linter.unusedVariables false
universe u v w
def idt {α : Sort u} (a : α) : α := a
def const2 {α : Sort u} {β : Sort v} (a : α) (_ : β) : α := a
def len {α : Type u} : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1
def swap {α : Type u} {β : Type v} (p : α × β) : β × α := (p.2, p.1)
inductive Tree (α : Type u) : Type u where
  | leaf (a : α) | node (l r : Tree α)
def Tree.count {α : Type u} : Tree α → Nat
  | .leaf _ => 1
  | .node l r => l.count + r.count
def Tree.map {α : Type u} {β : Type v} (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)
def Tree.fold {α : Type u} {β : Sort v} (f : α → β) (g : β → β → β) : Tree α → β
  | .leaf a => f a
  | .node l r => g (l.fold f g) (r.fold f g)
structure Obj : Type (u + 1) where
  carrier : Type u
  measure : carrier → Nat
  pt : carrier
def Obj.val (o : Obj.{u}) : Nat := o.measure o.pt
def natObj : Obj.{0} := ⟨Nat, Nat.succ, 41⟩
def typeObj : Obj.{1} := ⟨Type, fun _ => 5, Nat⟩
def fnObj : Obj.{0} := ⟨Nat → Nat, fun f => f 10, (· * 3)⟩
def upObj (o : Obj.{u}) : Obj.{max u v} := ⟨ULift.{v} o.carrier, fun x => o.measure x.down, ⟨o.pt⟩⟩
def CN := ∀ α : Type, (α → α) → α → α
def CN1 := ∀ α : Type 1, (α → α) → α → α
def c3 : CN := fun _ f x => f (f (f x))
def c31 : CN1 := fun _ f x => f (f (f x))
def PolyN.{k} := ∀ α : Type k, (α → α) → α → α
def poly (n : Nat) : PolyN.{u} := fun _ f x => n.rec x (fun _ r => f r)
def ff (α : Type u) (n : Nat) : Nat := n.rec (motive := fun _ => List α → Nat) len (fun _ r xs => r xs + 1) []
example : idt 5 = 5 := by decide +kernel
example : idt (idt 5) = 5 := by decide +kernel
example : idt idt 5 = 5 := by decide +kernel
example : idt (@idt) (@idt Nat) 5 = 5 := by decide +kernel
example : const2 5 Type = 5 := by decide +kernel
example : (const2 5 (rfl : 1 = 1)) = 5 := by decide +kernel
example : const2 (const2 Nat.succ Nat) (Type 3) 5 = 6 := by decide +kernel
example : len [1, 2, 3] = 3 := by decide +kernel
example : len [Nat, Bool] = 2 := by decide +kernel
example : len [Type, Type 0] = 2 := by decide +kernel
example : len [[Nat], [Bool, Nat]] = 2 := by decide +kernel
example : len ([] : List (Type 5)) = 0 := by decide +kernel
example : len (swap (Nat, [1, 2, 3])).1 = 3 := by decide +kernel
example : (swap (swap (5, Nat))).1 = 5 := by decide +kernel
example : (Tree.node (.leaf 1) (.node (.leaf 2) (.leaf 3))).count = 3 := by decide +kernel
example : (Tree.node (.leaf Nat) (.node (.leaf Nat) (.leaf Bool))).count = 3 := by decide +kernel
example : ((Tree.node (.leaf Nat) (.node (.leaf Nat) (.leaf Bool)) |>.map (fun _ => 4) |>.fold id (· + ·))) = 12 := by decide +kernel
example : (((Tree.node (.leaf 1) (.leaf 2)).map (fun n => ULift.up.{3} n)).fold (·.down) (· + ·)) = 3 := by decide +kernel
example : ((Tree.node (.leaf 3) (.leaf 4)).fold (fun a => fun k => a + k) (fun f g => fun k => f (g (k * 2))) 1) = 9 := by decide +kernel
example : natObj.val = 42 := by decide +kernel
example : typeObj.val = 5 := by decide +kernel
example : fnObj.val = 30 := by decide +kernel
example : (upObj.{0, 3} natObj).val = 42 := by decide +kernel
example : (upObj.{0, 1} (upObj.{0, 0} fnObj)).val = 30 := by decide +kernel
example : ([natObj, fnObj].map Obj.val).foldl (· + ·) 0 = 72 := by decide +kernel
example : c3 Nat Nat.succ 0 = 3 := by decide +kernel
example : (c3 (Nat → Nat) (fun f => fun x => f (f x)) Nat.succ 0) = 8 := by decide +kernel
example : ((c31 (ULift Nat) (fun x => ⟨x.down * 2⟩) ⟨1⟩).down) = 8 := by decide +kernel
example : poly.{0} 5 Nat Nat.succ 0 = 5 := by decide +kernel
example : ((poly.{2} 5 (ULift.{2} Nat) (fun x => ⟨x.down * 3⟩) ⟨1⟩).down) = 243 := by decide +kernel
example : len (poly.{1} 4 (List Type) (List.cons Nat) []) = 4 := by decide +kernel
example : ff Nat 3 + ff Type 4 + ff (Type 1) 5 = 12 := by decide +kernel
example : (ULift.up.{4} 5).down = 5 := by decide +kernel
example : (PLift.up 5).down = 5 := by decide +kernel
example : (PLift.up (ULift.up.{1} 5)).down.down = 5 := by decide +kernel
example : (⟨5, 6⟩ : PProd Nat Nat).2 = 6 := by decide +kernel
example : (⟨5, Nat⟩ : PProd Nat Type).1 = 5 := by decide +kernel
example : ((⟨5, rfl⟩ : PProd Nat (1 = 1)).1) = 5 := by decide +kernel
example : (⟨5, 6⟩ : MProd Nat Nat).1 = 5 := by decide +kernel
example : ((⟨Nat, 6⟩ : (α : Type) × α).1 |> fun _ => 3) = 3 := by decide +kernel
example : ((fun (x : (α : Type) × (α → Nat) × α) => x.2.1 x.2.2) ⟨Bool, (fun b => cond b 3 4), false⟩) = 4 := by decide +kernel
example : ((([⟨Bool, (fun b => cond b 3 4), false⟩, ⟨Nat, Nat.succ, 7⟩] : List ((α : Type) × (α → Nat) × α)).map (fun x => x.2.1 x.2.2)).foldl (· + ·) 0) = 12 := by decide +kernel
example : (@PUnit.rec.{1, 5} (fun _ => Nat) 3 .unit) = 3 := by decide +kernel
example : (@PUnit.rec.{2, 0} (fun _ => Type) Nat .unit |> fun _ => 3) = 3 := by decide +kernel
example : ((@Nat.rec.{2} (fun _ => Type) Nat (fun _ r => r → r) 0 |> fun _ => 12)) = 12 := by decide +kernel
example : (@Nat.rec.{2} (fun _ => ULift.{1} Nat) ⟨5⟩ (fun n r => ⟨n + r.down⟩) 4 |>.down) = 11 := by decide +kernel
example : (@List.rec.{1, 1} Type (fun _ => Nat) 0 (fun _ _ r => r + 2) [Nat, Bool, Nat]) = 6 := by decide +kernel
example : (@List.rec.{2, 0} Nat (fun _ => Type) Bool (fun _ _ r => Nat × r) [1, 2] |> fun _ => 1) = 1 := by decide +kernel
example : ((fun (α : Type 1) (f : α → Nat) (x : α) => f x) Type (fun _ => 9) Nat) = 9 := by decide +kernel
example : len [Nat, Bool] = 2 := rfl
example : idt idt 5 = 5 := rfl
example : natObj.val = 42 := rfl
example : (upObj.{0, 3} natObj).val = 42 := rfl
example : len [Type, Type 0] = 2 := by decide
example : (Tree.node (.leaf Nat) (.leaf Bool)).count = 2 := by decide
