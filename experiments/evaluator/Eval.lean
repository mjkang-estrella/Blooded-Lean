import Spec
open Lean (Name)
namespace VE

structure CtorInfo where
  name : Name
  ind : Name
  tag : Nat
  np : Nat
  nf : Nat

mutual
inductive Code
  | var (i : Nat)
  | lit (n : Nat)
  | lam (b : Code)
  | app (f a : Code)
  | letE (v b : Code)
  | proj (S : Name) (i : Nat) (e : Code)
  | glob (th : Thunk Val)
  | head (h : Head)
  | bin (o : Op) (a b : Code)
  | succ (a : Code)
  | err
inductive Head
  | ctor (ci : CtorInfo)
  | succ
  | elim (nat : Bool) (npre nidx : Nat) (rules : Array RuleCode)
  | bin (o : Op)
inductive RuleCode
  | mk (ctor : Name) (code : Code)
inductive Val
  | err
  | nat (n : Nat)
  | ctor (ci : CtorInfo) (fields : List Val)
  | clos (b : Code) (ρ : List Val)
  | pap (h : Head) (args : List Val)
  | delayed (th : Thunk Val)
end
instance : Inhabited Code := ⟨.err⟩
instance : Inhabited Val := ⟨.err⟩
instance : Inhabited RuleCode := ⟨.mk .anonymous .err⟩

@[inline] def force : Val → Val
  | .delayed th => th.get
  | v => v

def look : List Val → Nat → Val
  | [], _ => .err
  | v :: _, 0 => v
  | _ :: ρ, i+1 => look ρ i

def trueI : CtorInfo := ⟨``Bool.true, ``Bool, 1, 0, 0⟩
def falseI : CtorInfo := ⟨``Bool.false, ``Bool, 0, 0, 0⟩
def boolV (b : Bool) : Val := if b then .ctor trueI [] else .ctor falseI []

/-- Shifts and powers with more bits than about this give no result. GMP ends the program when
there is no memory. The other operations have no limit. -/
def maxBits : Nat := 1073741824

def op : Op → Nat → Nat → Val
  | .add, a, b => .nat (a + b)
  | .sub, a, b => .nat (a - b)
  | .mul, a, b => .nat (a * b)
  | .div, a, b => .nat (a / b)
  | .mod, a, b => .nat (a % b)
  | .gcd, a, b => .nat (Nat.gcd a b)
  | .beq, a, b => boolV (Nat.beq a b)
  | .ble, a, b => boolV (Nat.ble a b)
  | .land, a, b => .nat (Nat.land a b)
  | .lor, a, b => .nat (Nat.lor a b)
  | .xor, a, b => .nat (Nat.xor a b)
  | .shl, a, b => if a.log2 + b ≤ maxBits then .nat (Nat.shiftLeft a b) else .err
  | .shr, a, b => .nat (Nat.shiftRight a b)
  | .pow, a, b => if (a.log2 + 1) * b ≤ maxBits then .nat (Nat.pow a b) else .err

abbrev Ev := Code → List Val → List Val → Val

@[inline] def delay (ev : Ev) (c : Code) (ρ : List Val) : Val :=
  match c with
  | .var i => look ρ i
  | .lit n => .nat n
  | .lam b => .clos b ρ
  | .glob th => .delayed th
  | .err => .err
  | c => .delayed (Thunk.mk fun _ => ev c ρ [])

def dropV : Nat → List Val → List Val
  | 0, σ => σ
  | _+1, [] => []
  | k+1, _ :: σ => dropV k σ

/-- The first `k` elements of `a`, then `b`. -/
def takeApp : Nat → List Val → List Val → List Val
  | 0, _, b => b
  | _+1, [], b => b
  | k+1, v :: a, b => v :: takeApp k a b

def appV : List Val → List Val → List Val
  | [], b => b
  | v :: a, b => v :: appV a b

@[specialize] def runRule (ev : Ev) (self : Head) (rules : Array RuleCode) (tag : Nat) (name : Name) (args : List Val) : Val :=
  match rules[tag]? with
  | some (.mk c code) => if c = name then ev code [.pap self []] args else .err
  | none => .err

@[specialize] def runHead (ev : Ev) (h : Head) (σ : List Val) : Val :=
  match h with
  | .ctor ci =>
    if σ.length = ci.np + ci.nf then .ctor ci (dropV ci.np σ) else .pap h σ
  | .succ => match σ with
    | [a] => match force a with
      | .nat n => .nat (n+1)
      | _ => .err
    | _ => .pap h σ
  | .bin o => match σ with
    | [a, b] => match force a with
      | .nat x => match force b with
        | .nat y => op o x y
        | _ => .err
      | _ => .err
    | _ => .pap h σ
  | .elim nat npre nidx rules =>
    match dropV (npre + nidx) σ with
    | [] => .pap h σ
    | m :: rest =>
      match force m with
      | .nat 0 => if nat then runRule ev h rules 0 ``Nat.zero (takeApp npre σ rest) else .err
      | .nat (k+1) => if nat then runRule ev h rules 1 ``Nat.succ (takeApp npre σ (.nat k :: rest)) else .err
      | .ctor ci fs => runRule ev h rules ci.tag ci.name (takeApp npre σ (appV fs rest))
      | _ => .err

@[inline] def applyV (ev : Ev) (v : Val) (σ : List Val) : Val :=
  match σ with
  | [] => v
  | a :: σ' => match v with
    | .clos b ρ => ev b (a :: ρ) σ'
    | .pap h args => runHead ev h (appV args (a :: σ'))
    | _ => .err

def eval : Nat → Code → List Val → List Val → Val
  | 0, _, _, _ => .err
  | n+1, c, ρ, σ =>
    match c with
    | .var i => applyV (eval n) (force (look ρ i)) σ
    | .lit k => applyV (eval n) (.nat k) σ
    | .lam b => match σ with
      | [] => .clos b ρ
      | v :: σ => eval n b (v :: ρ) σ
    | .app f a => eval n f ρ (delay (eval n) a ρ :: σ)
    | .letE v b => eval n b (delay (eval n) v ρ :: ρ) σ
    | .proj S i e => match eval n e ρ [] with
      | .ctor ci fs => if ci.ind = S then applyV (eval n) (force (look fs i)) σ else .err
      | _ => .err
    | .glob th => applyV (eval n) th.get σ
    | .head h => runHead (eval n) h σ
    | .bin o a b => match eval n a ρ [] with
      | .nat x => match eval n b ρ [] with
        | .nat y => applyV (eval n) (op o x y) σ
        | _ => .err
      | _ => .err
    | .succ a => match eval n a ρ [] with
      | .nat x => applyV (eval n) (.nat (x+1)) σ
      | _ => .err
    | .err => .err
end VE
