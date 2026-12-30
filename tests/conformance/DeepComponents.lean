import Lean
open Lean

/-! Translation uses most of a small stack and then has to rebuild a deep term: a component of a
closed pair, or the value of a local definition. `scripts/test.py` sets the size of the stack. -/
def nat := mkConst ``Nat
def succs : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => succs k (.app (mkConst ``Nat.succ) e)
def add (n : Name) (type value : Expr) (hints : ReducibilityHints) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints, safety := .safe })
/-- `((fun x => (x + x, x + 990)) 5).2` -/
def part : Expr := .proj ``Prod 1 (.app (.lam `x nat (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (mkNatAdd (.bvar 0) (.bvar 0)) (succs 990 (.bvar 0))) .default) (mkRawNatLit 5))
/-- `let y := z + 2000; if y = 0 then 0 else 7`, where `z` is closed or a parameter -/
def deep (z : Expr) : Expr :=
  .letE `y nat (succs 2000 z) (mkApp4 (mkConst ``Nat.rec [1]) (.lam `n nat nat .default) (mkRawNatLit 0)
    (.lam `n nat (.lam `r nat (mkRawNatLit 7) .default) .default) (.bvar 0)) false
def pick (b x y : Expr) : Expr :=
  mkApp4 (mkConst ``Bool.rec [1]) (.lam `b (mkConst ``Bool) nat .default) x y b
run_cmd Elab.Command.liftCoreM do
  add `s50 (mkForall `n .default nat nat) (.lam `n nat (succs 50 (.bvar 0)) .default) .abbrev
  let define (name : Name) (e : Expr) := add name (mkForall `b .default (mkConst ``Bool) (mkForall `n .default nat nat))
    (.lam `b (mkConst ``Bool) (.lam `n nat (pick (.bvar 1) e (.bvar 0)) .default) .default) (.regular 1)
  let mut e : Expr := .bvar 0
  for _ in [0:600] do e := pick (.bvar 1) part e
  for _ in [0:14] do e := .app (mkConst `s50) e
  define `F e
  for (name, z) in [(`G, mkRawNatLit 5), (`H, .bvar 0)] do
    let mut chain : Expr := .bvar 0
    for _ in [0:2000] do chain := mkApp2 (mkConst ``Nat.sub) (deep z) chain
    define name chain
example : Nat.beq (F true 3) 3 = true := by decide +kernel
example : Nat.beq (G true 3) 3 = true := by decide +kernel
example : Nat.beq (H true 3) 3 = true := by decide +kernel
example : Nat.beq (2 ^ 100 % 7) 2 = true := by decide +kernel
