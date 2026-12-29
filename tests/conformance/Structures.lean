-- Structures, parameters, inheritance, projections of projections, eta and unit-like types.
set_option linter.unusedVariables false
structure P (α : Type u) (β : Type v) where
  fst : α
  snd : β
deriving Inhabited
structure Point where
  x : Nat
  y : Nat := 7
deriving DecidableEq
structure Point3 extends Point where
  z : Nat
structure Tagged (n : Nat) (α : Type u) extends P α Nat where
  tag : Nat := n * 2
  ok : 0 < n + 1 := by omega
structure Deep where
  a : P (P Nat Bool) (List (P Nat Nat))
  f : P Nat Nat → Point3
structure Solo where
  only : Nat
structure Wrap (α : Type u) where
  get : α
structure Empt where
deriving Inhabited
structure Prf (n : Nat) where
  h : n = n
structure Dep where
  n : Nat
  v : Fin (n + 1)
  g : Fin (n + 1) → Nat
structure Cls where
  carrier : Type
  dec : DecidableEq carrier
  pt : carrier
class HasSize (α : Type u) where
  size : α → Nat
  bias : Nat := 1
def P.swap (p : P α β) : P β α := ⟨p.snd, p.fst⟩
def P.map (f : α → γ) (g : β → δ) (p : P α β) : P γ δ := { fst := f p.fst, snd := g p.snd }
def Point.norm (p : Point) : Nat := p.x * p.x + p.y * p.y
def p3 : Point3 := { x := 1, y := 2, z := 3 }
def deep : Deep := { a := ⟨⟨5, true⟩, [⟨1, 2⟩, ⟨3, 4⟩]⟩, f := fun p => { x := p.fst, y := p.snd, z := p.fst + p.snd } }
def dep : Dep := ⟨4, 2, fun i => i.val * 10⟩
def bump : Nat → Point → Point
  | 0, p => p
  | n+1, p => bump n { p with x := p.y, y := p.x + p.y }
def count (e : Empt) : Nat := match e with | {} => 4
instance : HasSize Nat := ⟨id, 5⟩
instance [HasSize α] [HasSize β] : HasSize (P α β) := { size := fun p => HasSize.size p.fst + 10 * HasSize.size p.snd }
def total (α : Type u) [i : HasSize α] (a : α) : Nat := i.size a * i.bias

example : (P.mk 3 4).fst = 3 := by decide +kernel
example : (P.mk 3 4).swap.fst = 4 := by decide +kernel
example : (P.mk 3 (P.mk 4 5)).snd.snd = 5 := by decide +kernel
example : (P.mk (P.mk 3 1) (P.mk 4 5)).swap.fst.swap.fst = 5 := by decide +kernel
example : (((P.mk 3 4).map Nat.succ (fun x => P.mk x x)).snd.fst) = 4 := by decide +kernel
example : (({ x := 5 } : Point).y) = 7 := by decide +kernel
example : (({ x := 5 } : Point).norm) = 74 := by decide +kernel
example : p3.x = 1 := by decide +kernel
example : p3.y = 2 := by decide +kernel
example : p3.z = 3 := by decide +kernel
example : p3.toPoint.norm = 5 := by decide +kernel
example : p3.norm = 5 := by decide +kernel
example : ({ p3 with y := 20 }.norm) = 401 := by decide +kernel
example : ({ p3 with z := 20 }.z + { p3 with z := 20 }.x) = 21 := by decide +kernel
example : ({ p3 with toPoint := ⟨9, 9⟩ }.y) = 9 := by decide +kernel
example : (({ fst := true, snd := 8 } : Tagged 6 Bool).tag) = 12 := by decide +kernel
example : (({ fst := true, snd := 8 } : Tagged 6 Bool).fst) = true := by decide +kernel
example : (({ fst := true, snd := 8 } : Tagged 6 Bool).toP.swap.fst) = 8 := by decide +kernel
example : deep.a.fst.fst = 5 := by decide +kernel
example : deep.a.fst.snd = true := by decide +kernel
example : deep.a.snd.length = 2 := by decide +kernel
example : (deep.f ⟨30, 12⟩).z = 42 := by decide +kernel
example : (deep.f ⟨30, 12⟩).toPoint.y = 12 := by decide +kernel
example : ((deep.a.snd.map deep.f).foldl (fun s q => 2 * s + q.z) 0) = 13 := by decide +kernel
example : (({ deep with f := fun _ => p3 }.f ⟨30, 12⟩).z) = 3 := by decide +kernel
example : (Solo.mk 4).only = 4 := by decide +kernel
example : (Wrap.mk (Wrap.mk (Wrap.mk 6))).get.get.get = 6 := by decide +kernel
example : count {} = 4 := by decide +kernel
example : dep.g dep.v = 20 := by decide +kernel
example : dep.v.val = 2 := by decide +kernel
example : (({ dep with g := fun i => i.val + dep.n }).g 3) = 7 := by decide +kernel
example : ((bump 10 { x := 0, y := 1 }).x) = 55 := by decide +kernel
example : ((bump 200 { x := 0, y := 1 }).y) = 453973694165307953197296969697410619233826 := by decide +kernel
example : (decide (bump 3 ⟨1, 1⟩ = ⟨3, 5⟩)) = true := by decide +kernel
example : (decide (bump 3 ⟨1, 1⟩ = ⟨3, 6⟩)) = false := by decide +kernel
example : total Nat 3 = 15 := by decide +kernel
example : total (P Nat Nat) ⟨3, 4⟩ = 43 := by decide +kernel
example : total (P (P Nat Nat) Nat) ⟨⟨3, 4⟩, 5⟩ = 93 := by decide +kernel
example : HasSize.bias Nat = 5 := by decide +kernel
example : HasSize.bias (P Nat Nat) = 1 := by decide +kernel
example : ((fun c : Cls => match c.dec c.pt c.pt with | isTrue _ => 1 | isFalse _ => 0) ⟨Nat, inferInstance, 5⟩) = 1 := by decide +kernel
example : ((fun c : Cls => match c.dec c.pt c.pt with | isTrue _ => 1 | isFalse _ => 0) ⟨Bool, inferInstance, true⟩) = 1 := by decide +kernel
-- Projections used as functions and written through recursors.
example : (([p3, { p3 with x := 10 }].map (·.x)).foldl (· + ·) 0) = 11 := by decide +kernel
example : ([P.mk 1 2, P.mk 3 4].map P.snd).foldl (· + ·) 0 = 6 := by decide +kernel
example : (([p3].map Point3.toPoint |>.map Point.y).foldl (· + ·) 0) = 2 := by decide +kernel
example : (@P.rec Nat Nat (fun _ => Nat) (fun a b => a * 100 + b) (P.mk 3 4).swap) = 403 := by decide +kernel
example : (@Point.rec (fun _ => Nat → Nat) (fun a b c => a * 100 + b + c) (bump 5 ⟨1, 1⟩) 1000) = 1813 := by decide +kernel
example : (@Point3.casesOn (fun _ => Nat) p3 (fun p z => p.norm + z)) = 8 := by decide +kernel
example : (@Empt.rec (fun _ => Nat) 6 {}) = 6 := by decide +kernel
example : (@Prf.rec 3 (fun _ => Nat) (fun _ => 6) ⟨rfl⟩) = 6 := by decide +kernel
example : (@Dep.rec (fun _ => Nat) (fun n v g => n + v.val + g v) dep) = 26 := by decide +kernel
-- Eta: a recursor on an opaque structure value exposes its projections, a unit-like value needs no constructor.
opaque someUnit : Empt
opaque somePair : P Nat Nat
opaque someUnit' : Unit
example : (@P.rec Nat Nat (fun _ => Nat) (fun _ _ => 5) somePair) = 5 := by decide +kernel
example : (@Empt.rec (fun _ => Nat) 6 someUnit) = 6 := by decide +kernel
example : (@PUnit.rec (fun _ => Nat) 7 someUnit') = 7 := by decide +kernel
example : (match somePair with | ⟨_, _⟩ => 9) = 9 := by decide +kernel
example : (match someUnit' with | () => 10) = 10 := by decide +kernel
example : ((match someUnit with | {} => fun x => x + 1) 10) = 11 := by decide +kernel
example : (@Prod.rec Nat Nat (fun _ => Nat) (fun _ _ => 5) (somePair.fst, somePair.snd)) = 5 := by decide +kernel
example : (P.mk somePair.fst somePair.snd) = somePair := rfl
example (u v : Empt) : u = v := rfl
example (p : Point3) : p = ⟨⟨p.x, p.y⟩, p.z⟩ := rfl
example (n : Nat) : (P.mk n 3).swap.fst = 3 := rfl
example : (P.mk 3 (P.mk 4 5)).snd.snd = 5 := rfl
example : deep.a.fst.fst = 5 := rfl
example : (deep.f ⟨30, 12⟩).z = 42 := rfl
example : dep.g dep.v = 20 := rfl
example : ((bump 10 { x := 0, y := 1 }).x) = 55 := rfl
example : p3.norm = 5 := by decide
example : (({ fst := true, snd := 8 } : Tagged 6 Bool).tag) = 12 := by decide
