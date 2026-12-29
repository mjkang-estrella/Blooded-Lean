-- Type classes: unusual user instances for overloaded notation, default methods, diamonds, local instances.
set_option linter.unusedVariables false
namespace Odd
-- A Nat wrapper on which every operator means something else.
structure M where
  v : Nat
instance : Add M := ⟨fun a b => ⟨a.v * b.v + 1⟩⟩
instance : Mul M := ⟨fun a b => ⟨a.v - b.v⟩⟩
instance : Sub M := ⟨fun a b => ⟨a.v + b.v⟩⟩
instance : Div M := ⟨fun a _ => a⟩
instance : Mod M := ⟨fun _ b => b⟩
instance (n : Nat) : OfNat M n := ⟨⟨n + 100⟩⟩
instance : HPow M Nat M := ⟨fun a n => ⟨a.v * n⟩⟩
instance : LT M := ⟨fun a b => b.v < a.v⟩
instance (a b : M) : Decidable (a < b) := inferInstanceAs (Decidable (b.v < a.v))
instance : BEq M := ⟨fun a b => a.v % 10 == b.v % 10⟩
instance : Coe Nat M := ⟨fun n => ⟨n * 2⟩⟩
instance : AndOp M := ⟨fun a b => ⟨a.v ||| b.v⟩⟩
instance : HShiftLeft M Nat M := ⟨fun a n => ⟨a.v >>> n⟩⟩
instance : Inhabited M := ⟨⟨31⟩⟩
end Odd
open Odd
example : (M.mk 3 + M.mk 4).v = 13 := by decide +kernel
example : (M.mk 30 * M.mk 4).v = 26 := by decide +kernel
example : (M.mk 3 - M.mk 4).v = 7 := by decide +kernel
example : (M.mk 3 / M.mk 0).v = 3 := by decide +kernel
example : (M.mk 3 % M.mk 9).v = 9 := by decide +kernel
example : (3 : M).v = 103 := by decide +kernel
example : (3 + 4 : M).v = 10713 := by decide +kernel
example : (3 + 4 * 5 : M).v = 1 := by decide +kernel
example : ((2 : M) ^ (5 : Nat)).v = 510 := by decide +kernel
example : (decide ((3 : M) < 4)) = false := by decide +kernel
example : (decide ((4 : M) < 3)) = true := by decide +kernel
example : (if (4 : M) < 3 then 10 else 20) = 10 := by decide +kernel
example : ((M.mk 13 == M.mk 23)) = true := by decide +kernel
example : ((M.mk 13 != M.mk 24)) = true := by decide +kernel
example : (M.mk 3 + (4 : Nat)).v = 25 := by decide +kernel
example : ((M.mk 12 &&& M.mk 3).v) = 15 := by decide +kernel
example : ((M.mk 12 <<< 2).v) = 3 := by decide +kernel
example : (default : M).v = 31 := by decide +kernel
example : ([M.mk 1, M.mk 2, M.mk 3].foldl (fun a b => a + b) (M.mk 0) |>.v) = 10 := by decide +kernel
example : ([M.mk 13, M.mk 14].contains (M.mk 113)) = true := by decide +kernel
-- Operators on Nat itself through explicitly supplied or shadowing instances.
example : (@HAdd.hAdd Nat Nat Nat ⟨fun a b => a * 10 + b⟩ 3 4) = 34 := by decide +kernel
example : @HAdd.hAdd Nat Nat Nat ⟨Nat.mul⟩ 3 4 = 12 := by decide +kernel
example : (@HAdd.hAdd Nat Nat Nat ⟨fun a b => Nat.add a (Nat.add b 1)⟩ 3 4) = 8 := by decide +kernel
example : @HMul.hMul Nat Nat Nat ⟨Nat.add⟩ 3 4 = 7 := by decide +kernel
example : (@HSub.hSub Nat Nat Nat ⟨fun a b => b - a⟩ 3 4) = 1 := by decide +kernel
example : @HMod.hMod Nat Nat Nat ⟨Nat.div⟩ 17 5 = 3 := by decide +kernel
example : @HDiv.hDiv Nat Nat Nat ⟨Nat.mod⟩ 17 5 = 2 := by decide +kernel
example : (@BEq.beq Nat ⟨fun a b => Nat.ble a b⟩ 3 4) = true := by decide +kernel
example : @Add.add Nat ⟨Nat.sub⟩ 9 4 = 5 := by decide +kernel
example : @OfNat.ofNat Nat 5 ⟨6⟩ = 6 := by decide +kernel
example : @OfNat.ofNat Nat 0 ⟨1⟩ + 0 = 1 := by decide +kernel
example : @Nat.add (@OfNat.ofNat Nat 5 ⟨50⟩) 5 = 55 := by decide +kernel
example : (@decide (@LE.le Nat ⟨fun a b => b < a⟩ 3 4) (Nat.decLt 4 3)) = false := by decide +kernel
section
local instance (priority := high) weird : HAdd Nat Nat Nat := ⟨fun a b => a * b⟩
example : 3 + 4 + 5 = 12 := by decide +kernel
example : [3, 4, 5].foldl (· + ·) 1 = 13 := by decide +kernel
example : [3, 4, 5].foldl Nat.add 1 = 13 := by decide +kernel
example : ((fun x : Nat => x + x) 9) = 81 := by decide +kernel
end
section
local instance (priority := high) oddLt : LT Nat := ⟨fun a b => b < a + 1⟩
local instance (priority := high) (a b : Nat) : Decidable (@LT.lt Nat oddLt a b) := Nat.decLt b (a + 1)
example : (decide ((5 : Nat) < 4)) = true := by decide +kernel
example : (decide ((4 : Nat) < 5)) = false := by decide +kernel
example : (if (4 : Nat) < 4 then 1 else 0) = 1 := by decide +kernel
end
-- A little algebraic hierarchy with parents, defaults, and dictionary passing.
class Mag (α : Type u) where
  op : α → α → α
class Mon (α : Type u) extends Mag α where
  e : α
  pw : Nat → α → α := fun n x => Nat.rec e (fun _ r => op x r) n
class Mon2 (α : Type u) extends Mon α where
  op2 : α → α → α := fun a b => op b a
instance addMon : Mon Nat := { op := Nat.add, e := 0 }
@[reducible] def mulMon : Mon Nat := { op := Nat.mul, e := 1 }
@[reducible] def maxMon : Mon Nat := { op := max, e := 0, pw := fun _ x => x }
instance [Mon α] [Mon β] : Mon (α × β) := { op := fun p q => (Mag.op p.1 q.1, Mag.op p.2 q.2), e := (Mon.e, Mon.e) }
instance : Mon (List α) := { op := List.append, e := [] }
instance : Mon2 (Nat → Nat) := { op := fun f g x => f (g x), e := id }
def mconcat [Mon α] : List α → α := List.foldr Mag.op Mon.e
example : mconcat [3, 4, 5] = 12 := by decide +kernel
example : @mconcat _ mulMon [3, 4, 5] = 60 := by decide +kernel
example : @mconcat _ maxMon [3, 4, 5] = 5 := by decide +kernel
example : Mon.pw 5 7 = 35 := by decide +kernel
example : @Mon.pw _ mulMon 5 7 = 16807 := by decide +kernel
example : @Mon.pw _ maxMon 5 7 = 7 := by decide +kernel
example : (mconcat [(1, 2), (3, 4), (5, 6)]).2 = 12 := by decide +kernel
example : (@mconcat _ (@instMonProd _ _ mulMon addMon) [(1, 2), (3, 4), (5, 6)]).1 = 15 := by decide +kernel
example : (mconcat [[1, 2], [3], []]).length = 3 := by decide +kernel
example : mconcat [Nat.succ, (· * 2), Nat.pred] 10 = 19 := by decide +kernel
example : Mon2.op2 Nat.succ (· * 2) 10 = 22 := by decide +kernel
example : Mon.pw 4 (· * 3) 1 = 81 := by decide +kernel
-- Classes on type constructors.
class Cont (f : Type → Type) where
  toL : f α → List α
  single : α → f α
instance : Cont List := ⟨id, fun a => [a, a]⟩
instance : Cont Option := ⟨Option.toList, some⟩
def total (f : Type → Type) [Cont f] (g : α → Nat) (x : f α) : Nat := ((Cont.toL x).map g).foldl (· + ·) 0
example : total List id [1, 2, 3] = 6 := by decide +kernel
example : total Option Nat.succ (some 6) = 7 := by decide +kernel
example : total Option Nat.succ none = 0 := by decide +kernel
example : total List id (Cont.single 8) = 16 := by decide +kernel
example : total Option id (Cont.single 8) = 8 := by decide +kernel
example : ((do let x ← [1, 2, 3].head?; let y ← [5, 6].getLast?; pure (x * y) : Option Nat).getD 0) = 6 := by decide +kernel
example : ((do let x ← [1, 2, 3].head?; let _ ← ([] : List Nat).head?; pure x : Option Nat).getD 99) = 99 := by decide +kernel
def act (x : Nat) : StateM Nat Nat := fun s => (x + s, s + 1)
example : (((act 4 >>= fun a => act (a * 2)) 10).1) = 39 := by decide +kernel
example : (((act 4 >>= fun a => act (a * 2)) 10).2) = 12 := by decide +kernel
example : ((StateT.run (do modify (· + 3); let s ← get; set (s * 2); return s : StateM Nat Nat) 4).2) = 14 := by decide +kernel
def looped (xs : List Nat) : Nat := Id.run do
  let mut x := 1
  for i in xs do
    if i == 3 then continue
    if i == 6 then break
    x := x * i + 1
  return x
example : looped [1, 2, 3, 4, 5, 6, 7] = 106 := by decide +kernel
example : looped [] = 1 := by decide +kernel
example : (3 + 4 : M).v = 10713 := rfl
example : (M.mk 30 * M.mk 4).v = 26 := rfl
example : mconcat [3, 4, 5] = 12 := rfl
example : (3 + 4 : M).v = 10713 := by decide
example : @mconcat _ mulMon [3, 4, 5] = 60 := by decide
