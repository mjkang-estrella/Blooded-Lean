import Lean
open Lean

/-! Translation uses most of a small stack and then has to rebuild a component of a closed pair,
which is a deep term. `scripts/test.py` sets the size of the stack. -/
def nat := mkConst ``Nat
def succs : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => succs k (.app (mkConst ``Nat.succ) e)
def add (n : Name) (type value : Expr) (hints : ReducibilityHints) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints, safety := .safe })
/-- `((fun x => (x + x, x + 990)) 5).2` -/
def part : Expr := .proj ``Prod 1 (.app (.lam `x nat (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (mkNatAdd (.bvar 0) (.bvar 0)) (succs 990 (.bvar 0))) .default) (mkRawNatLit 5))
def pick (b x y : Expr) : Expr :=
  mkApp4 (mkConst ``Bool.rec [1]) (.lam `b (mkConst ``Bool) nat .default) x y b
run_cmd Elab.Command.liftCoreM do
  add `s50 (mkForall `n .default nat nat) (.lam `n nat (succs 50 (.bvar 0)) .default) .abbrev
  let mut e : Expr := .bvar 0
  for _ in [0:600] do e := pick (.bvar 1) part e
  for _ in [0:14] do e := .app (mkConst `s50) e
  add `F (mkForall `b .default (mkConst ``Bool) (mkForall `n .default nat nat))
    (.lam `b (mkConst ``Bool) (.lam `n nat (pick (.bvar 1) e (.bvar 0)) .default) .default) (.regular 1)
example : Nat.beq (F true 3) 3 = true := by decide +kernel
example : Nat.beq (2 ^ 100 % 7) 2 = true := by decide +kernel
