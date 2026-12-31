import Lean
import Eval
set_option linter.unusedVariables false
/-! Time the proved evaluator on theorems by `decide +kernel` of an imported module.
The translation from `Lean.Expr` in this file is not proved. -/
open Lean

namespace VE


structure St where
  globs : Std.HashMap Name Code := {}

abbrev M := ReaderT Environment (StateM St)

def opOf : Name → Option Op
  | ``Nat.add => some .add | ``Nat.sub => some .sub | ``Nat.mul => some .mul | ``Nat.div => some .div
  | ``Nat.mod => some .mod | ``Nat.gcd => some .gcd | ``Nat.beq => some .beq | ``Nat.ble => some .ble
  | ``Nat.land => some .land | ``Nat.lor => some .lor | ``Nat.xor => some .xor
  | ``Nat.shiftLeft => some .shl | ``Nat.shiftRight => some .shr | ``Nat.pow => some .pow
  | _ => none

def fuel : Nat := 1000000000000000000

mutual
partial def expr (self : List (Name × Nat)) (depth : Nat) (e : Expr) : M Code := do
  match e with
  | .bvar i => return .var i
  | .lit (.natVal n) => return .lit n
  | .lit _ => return .err
  | .mdata _ e => expr self depth e
  | .lam _ _ b _ => return .lam (← expr self (depth+1) b)
  | .letE _ _ v b _ => return .letE (← expr self depth v) (← expr self (depth+1) b)
  | .proj S i e => return .proj S i (← expr self depth e)
  | .const c _ => match self.lookup c with
    | some k => return .var (depth + k)
    | none => const c
  | .app f a =>
    match f with
    | .const ``Nat.succ _ => return .succ (← expr self depth a)
    | .const ``OfNat.ofNat _ => app f a
    | .app (.const c _) x => match opOf c with
      | some o => return .bin o (← expr self depth x) (← expr self depth a)
      | none => app f a
    | _ => app f a
  | _ => return .err
where app f a := return .app (← expr self depth f) (← expr self depth a)
partial def const (c : Name) : M Code := do
  if let some r := (← get).globs[c]? then return r
  let r ← build c
  modify fun s => { s with globs := s.globs.insert c r }
  return r
partial def build (c : Name) : M Code := do
  if let some o := opOf c then return .head (.bin o)
  if c == ``Nat.zero then return .lit 0
  if c == ``Nat.succ then return .head .succ
  match (← read).find? c with
  | some (.defnInfo d) =>
    let b ← expr [] 0 d.value
    return .glob (Thunk.mk fun _ => eval fuel b [] [])
  | some (.ctorInfo i) =>
    if i.numParams + i.numFields == 0 then return .glob (Thunk.pure (.ctor ⟨c, i.induct, i.cidx, 0, 0⟩ []))
    return .head (.ctor ⟨c, i.induct, i.cidx, i.numParams, i.numFields⟩)
  | some (.recInfo r) =>
    let rules ← r.rules.toArray.mapM fun rl => return .mk rl.ctor (← expr [(c, 0)] 0 rl.rhs)
    return .head (.elim (c == ``Nat.rec) (r.numParams + r.numMotives + r.numMinors) r.numIndices rules)
  | _ => return .err
end

def Val.show : Val → String
  | .nat n => toString n
  | .ctor c fs => s!"{c.name} with {fs.length} fields"
  | _ => "no result"

end VE

open VE in
unsafe def main (args : List String) : IO Unit := do
  let mod :: names := args | throw (.userError "usage")
  initSearchPath (← findSysroot)
  let sp ← searchPathRef.get
  let extra := (← IO.getEnv "LEAN_PATH").getD "" |>.splitOn ":" |>.map System.FilePath.mk
  searchPathRef.set (extra ++ sp)
  withImportModules #[{ module := mod.toName }] {} fun env => do
    let some idx := env.getModuleIdx? mod.toName | throw (.userError "module")
    let cs := env.header.moduleData[idx.toNat]!.constNames
    for c in cs do
      if let some (.thmInfo t) := env.find? c then
        -- Lean moves a proof by `decide +kernel` to a theorem like `NAME._proof_1_1`.
        if names.isEmpty || names.any fun n => c.toString == n || (n ++ "._proof_").isPrefixOf c.toString then
          -- only proofs by of_decide_eq_true
          let some goal := (match t.value.consumeMData with
            | .app (.app (.app (.const ``of_decide_eq_true _) p) i) _ => some (mkApp2 (.const ``Decidable.decide []) p i)
            | _ => none) | continue
          let t0 ← IO.monoNanosNow
          let (code, st) := (expr [] 0 goal env).run {}
          let t1 ← IO.monoNanosNow
          let v := eval fuel code [] []
          let s := v.show
          IO.println s!"{c}: {s}"
          let t2 ← IO.monoNanosNow
          IO.println s!"  translate {(t1-t0)/1000} us ({st.globs.size} constants), run {(t2-t1)/1000} us"
