import Lean
/-! Substitutions on random terms with sharing, compared with a definition in Lean.
The printed numbers of heartbeats must agree with stock Lean. -/
open Lean

abbrev Cache := Std.HashMap (ExprStructEq × Nat) Expr

/-- Rebuilds `e`; `f` gives the results at variables and other leaves. -/
partial def rebuild (f : Expr → Nat → Option Expr) (e : Expr) (depth : Nat := 0) : StateM Cache Expr := do
  if let some r := (← get)[(ExprStructEq.mk e, depth)]? then return r
  let r ← match f e depth, e with
    | some r, _ => pure r
    | _, .app g a => return .app (← rebuild f g depth) (← rebuild f a depth)
    | _, .lam n t b i => return .lam n (← rebuild f t depth) (← rebuild f b (depth + 1)) i
    | _, .forallE n t b i => return .forallE n (← rebuild f t depth) (← rebuild f b (depth + 1)) i
    | _, .letE n t v b i => return .letE n (← rebuild f t depth) (← rebuild f v depth) (← rebuild f b (depth + 1)) i
    | _, .mdata d b => return .mdata d (← rebuild f b depth)
    | _, .proj s i b => return .proj s i (← rebuild f b depth)
    | _, _ => pure e
  modify (·.insert (ExprStructEq.mk e, depth) r)
  return r

def lift (e : Expr) (d : Nat) : Expr :=
  (rebuild (fun | .bvar i, o => some (.bvar (if i < o then i else i + d)) | _, _ => none) e).run' {} |>.run

def instantiateSpec (e : Expr) (s : Array Expr) : Expr :=
  (rebuild (fun
    | .bvar i, o => some <| if i < o then .bvar i else if h : i - o < s.size then lift s[i - o] o else .bvar (i - s.size)
    | _, _ => none) e).run' {} |>.run

def abstractSpec (e : Expr) (s : Array Expr) : Expr :=
  (rebuild (fun e o => if !e.isFVar && !e.isMVar then none else
    (List.range s.size).reverse.find? (fun i => s[i]! == e) |>.map fun i => .bvar (o + s.size - i - 1)) e).run' {} |>.run

structure Gen where
  seed : UInt64
abbrev M := StateT Gen CoreM

def rand (n : Nat) : M Nat := do
  let s := (← get).seed * 6364136223846793005 + 1442695040888963407
  set (Gen.mk s)
  return (s >>> 33).toNat % n

def leaf : M Expr := do
  match ← rand 12 with
  | 0 => return .const `c [.param `u]
  | 1 => return .sort (.succ (.param `u))
  | 2 => return .lit (.natVal (← rand 5))
  | 3 | 4 => return .fvar ⟨.num `x (← rand 4)⟩
  | 5 => return .mvar ⟨.num `x (← rand 4)⟩
  | 6 => return .bvar (1048000 + (← rand 575))
  | _ => return .bvar (← rand 7)

/-- Terms refer to earlier ones, mostly recent ones, so that many are shared. -/
def terms (n : Nat) : M (Array Expr) := do
  let mut a := #[← leaf, ← leaf]
  for _ in [0:n] do
    let size := a.size
    let pick : M Expr := do return a[size - 1 - (← rand (min size (1 + (← rand size))))]!
    let info : M BinderInfo := do return #[.default, .implicit, .instImplicit, .strictImplicit][← rand 4]!
    let next : M Expr := do match ← rand 12 with
      | 0 | 1 | 2 => leaf
      | 3 => return .lam (.num `y (← rand 3)) (← pick) (← pick) (← info)
      | 4 => return .forallE (.num `y (← rand 3)) (← pick) (← pick) (← info)
      | 5 => return .letE `z (← pick) (← pick) (← pick) ((← rand 2) == 0)
      | 6 => return .mdata (KVMap.empty.setBool `k ((← rand 2) == 0)) (← pick)
      | 7 => return .proj `S (← rand 3) (← pick)
      | _ => return .app (← pick) (← pick)
    a := a.push (← next)
  return a

/-- Indices far from the limit, since moving a variable up must not exceed it. -/
def small (a : Array Expr) : Array Expr := a.filter (·.looseBVarRange < 1000)

def same (what : String) (r spec : Expr) : CoreM Unit :=
  unless r.equal spec && r.hash == spec.hash && r.looseBVarRange == spec.looseBVarRange && r.hasFVar == spec.hasFVar do
    throwError "{what} differs"

def round (size : Nat) : M Nat := do
  let a ← terms size
  let values := small (← terms 12)
  let mut total := 0
  for e in a do
    let s ← (Array.range (← rand 5)).mapM fun _ => return values[← rand values.size]!
    let (i, j) := (← rand (s.size + 1), s.size)
    let one := values[0]!
    let before ← IO.getNumHeartbeats
    let r0 ← IO.lazyPure fun _ => e.instantiate s
    let r1 ← IO.lazyPure fun _ => e.instantiateRev s
    let r2 ← IO.lazyPure fun _ => e.instantiateRange i j s
    let r3 ← IO.lazyPure fun _ => e.instantiateRevRange i j s
    let r4 ← IO.lazyPure fun _ => e.instantiate1 one
    let r5 ← IO.lazyPure fun _ => e.abstract s
    let r6 ← IO.lazyPure fun _ => e.abstractRange i s
    let after ← IO.getNumHeartbeats
    total := total + (after - before)
    same "instantiate" r0 (instantiateSpec e s)
    same "instantiateRev" r1 (instantiateSpec e s.reverse)
    same "instantiateRange" r2 (instantiateSpec e s[i:j].toArray)
    same "instantiateRevRange" r3 (instantiateSpec e s[i:j].toArray.reverse)
    same "instantiate1" r4 (instantiateSpec e #[one])
    same "abstract" r5 (abstractSpec e s)
    same "abstractRange" r6 (abstractSpec e (s.extract 0 i))
  return total

run_cmd Elab.Command.liftCoreM do
  let mut total := 0
  for seed in [0:60] do
    total := total + (← (round (if seed % 10 == 0 then 400 else 40)).run' ⟨seed.toUInt64⟩)
  logInfo m!"{total} heartbeats"

universe u v
/-- The kernel replaces universe parameters in shared terms. -/
def twice {α : Sort u} {β : Sort v} (f : α → β → α) (a : α) (b : β) : α := f (f a b) b
theorem twice_eq : twice.{1, 1} (α := Nat) (fun a b => a * b + 1) 3 5 = 81 := by decide +kernel
theorem twice_type : twice.{2, 1} (α := Type) (fun a b => a × Fin b) Nat 5 = ((Nat × Fin 5) × Fin 5) := rfl
