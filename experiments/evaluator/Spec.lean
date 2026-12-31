/-! The reduction rules of Lean's kernel, as an inductive relation. -/
open Lean (Name)
namespace VE

inductive Lvl
  | zero | succ (u : Lvl) | max (u v : Lvl) | imax (u v : Lvl) | param (n : Name)

def Lvl.inst (ps : List Name) (ls : List Lvl) : Lvl → Lvl
  | .zero => .zero
  | .succ u => .succ (u.inst ps ls)
  | .max u v => .max (u.inst ps ls) (v.inst ps ls)
  | .imax u v => .imax (u.inst ps ls) (v.inst ps ls)
  | .param n => ((ps.zip ls).lookup n).getD (.param n)

inductive Term
  | bvar (i : Nat)
  | sort (u : Lvl)
  | const (c : Name) (ls : List Lvl)
  | app (f a : Term)
  | lam (ty b : Term)
  | pi (ty b : Term)
  | letE (ty v b : Term)
  | nat (n : Nat)
  | str (s : String)
  | proj (S : Name) (i : Nat) (e : Term)

namespace Term

/-- No loose bound variables at or above `k`. -/
def ClosedN : Nat → Term → Prop
  | k, .bvar i => i < k
  | _, .sort _ => True
  | _, .const _ _ => True
  | k, .app f a => ClosedN k f ∧ ClosedN k a
  | k, .lam ty b => ClosedN k ty ∧ ClosedN (k+1) b
  | k, .pi ty b => ClosedN k ty ∧ ClosedN (k+1) b
  | k, .letE ty v b => ClosedN k ty ∧ ClosedN k v ∧ ClosedN (k+1) b
  | _, .nat _ => True
  | _, .str _ => True
  | k, .proj _ _ e => ClosedN k e

abbrev Closed (t : Term) : Prop := ClosedN 0 t

/-- Replace the variables `k`, `k+1`, … by the closed terms `s`. -/
def sub (s : List Term) : Nat → Term → Term
  | k, .bvar i => if i < k then .bvar i else (s[i - k]?).getD (.bvar (i - s.length))
  | _, .sort u => .sort u
  | _, .const c ls => .const c ls
  | k, .app f a => .app (sub s k f) (sub s k a)
  | k, .lam ty b => .lam (sub s k ty) (sub s (k+1) b)
  | k, .pi ty b => .pi (sub s k ty) (sub s (k+1) b)
  | k, .letE ty v b => .letE (sub s k ty) (sub s k v) (sub s (k+1) b)
  | _, .nat n => .nat n
  | _, .str x => .str x
  | k, .proj S i e => .proj S i (sub s k e)

/-- Instantiate universe parameters. -/
def instL (ps : List Name) (ls : List Lvl) : Term → Term
  | .bvar i => .bvar i
  | .sort u => .sort (u.inst ps ls)
  | .const c us => .const c (us.map (·.inst ps ls))
  | .app f a => .app (f.instL ps ls) (a.instL ps ls)
  | .lam ty b => .lam (ty.instL ps ls) (b.instL ps ls)
  | .pi ty b => .pi (ty.instL ps ls) (b.instL ps ls)
  | .letE ty v b => .letE (ty.instL ps ls) (v.instL ps ls) (b.instL ps ls)
  | .nat n => .nat n
  | .str s => .str s
  | .proj S i e => .proj S i (e.instL ps ls)

def apps (f : Term) (as : List Term) : Term := as.foldl .app f

end Term

structure Rule where
  ctor : Name
  nfields : Nat
  rhs : Term

/-- What the rules need to know about a constant. -/
inductive Decl
  | defn (ps : List Name) (value : Term)
  /-- `ind` is the inductive type. -/
  | ctor (ind : Name) (nparams nfields : Nat)
  /-- `npre` counts parameters, motives and minor premises. -/
  | recr (ps : List Name) (npre nindices : Nat) (rules : List Rule)

abbrev Env := Name → Option Decl

/-- What the theorems assume about the environment: `Bool` and `Nat` have the usual constructors.
Like the kernel, the rule `bin` takes the operations on `Nat` by their names. It is right only if
these names have the definitions of Lean. -/
structure Std (E : Env) : Prop where
  true : E ``Bool.true = some (.ctor ``Bool 0 0)
  false : E ``Bool.false = some (.ctor ``Bool 0 0)
  zero : E ``Nat.zero = some (.ctor ``Nat 0 0)
  succ : E ``Nat.succ = some (.ctor ``Nat 0 1)

inductive Op
  | add | sub | mul | div | mod | gcd | beq | ble | land | lor | xor | shl | shr | pow

namespace Op
def name : Op → Name
  | add => ``Nat.add | sub => ``Nat.sub | mul => ``Nat.mul | div => ``Nat.div | mod => ``Nat.mod
  | gcd => ``Nat.gcd | beq => ``Nat.beq | ble => ``Nat.ble | land => ``Nat.land | lor => ``Nat.lor
  | xor => ``Nat.xor | shl => ``Nat.shiftLeft | shr => ``Nat.shiftRight | pow => ``Nat.pow

def bool (b : Bool) : Term := .const (if b then ``Bool.true else ``Bool.false) []

def result : Op → Nat → Nat → Term
  | add, a, b => .nat (a + b) | sub, a, b => .nat (a - b) | mul, a, b => .nat (a * b)
  | div, a, b => .nat (a / b) | mod, a, b => .nat (a % b) | gcd, a, b => .nat (Nat.gcd a b)
  | beq, a, b => bool (Nat.beq a b) | ble, a, b => bool (Nat.ble a b)
  | land, a, b => .nat (Nat.land a b) | lor, a, b => .nat (Nat.lor a b) | xor, a, b => .nat (Nat.xor a b)
  | shl, a, b => .nat (Nat.shiftLeft a b) | shr, a, b => .nat (Nat.shiftRight a b) | pow, a, b => .nat (Nat.pow a b)
end Op

open Term in
/-- One step of reduction between closed terms. -/
inductive Step (E : Env) : Term → Term → Prop
  | appL : Step E f f' → Step E (.app f a) (.app f' a)
  | appR : Step E a a' → Step E (.app f a) (.app f a')
  | projC : Step E e e' → Step E (.proj S i e) (.proj S i e')
  | beta : Closed a → Step E (.app (.lam ty b) a) (b.sub [a] 0)
  | zeta : Closed v → Step E (.letE ty v b) (b.sub [v] 0)
  | delta : E c = some (.defn ps v) → ps.length = ls.length → Step E (.const c ls) (v.instL ps ls)
  | iota : E r = some (.recr ps npre nidx rules) → ps.length = ls.length → rule ∈ rules →
      E rule.ctor = some (.ctor S np rule.nfields) →
      pre.length = npre → idx.length = nidx → cps.length = np → fs.length = rule.nfields →
      Step E (apps (.const r ls) (pre ++ (idx ++ [apps (.const rule.ctor ls') (cps ++ fs)])))
        (apps (rule.rhs.instL ps ls) (pre ++ fs))
  | proj : E c = some (.ctor S np nf) → cps.length = np → fs.length = nf → fs[i]? = some a →
      Step E (.proj S i (apps (.const c ls) (cps ++ fs))) a
  | zero : Step E (.nat 0) (.const ``Nat.zero [])
  | succ : Step E (.nat (n+1)) (.app (.const ``Nat.succ []) (.nat n))
  | litZero : Step E (.const ``Nat.zero []) (.nat 0)
  | litSucc : Step E (.app (.const ``Nat.succ []) (.nat n)) (.nat (n+1))
  | bin (o : Op) : Step E (.app (.app (.const o.name []) (.nat a)) (.nat b)) (o.result a b)

/-- Any number of steps. -/
inductive Red (E : Env) : Term → Term → Prop
  | refl : Red E t t
  | tail : Red E t u → Step E u v → Red E t v

end VE
