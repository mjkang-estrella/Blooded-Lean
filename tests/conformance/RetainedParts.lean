import Lean
open Lean

/-! Like `RetainedConstants`, for parts of the environment other than the values of
definitions: the rules of recursors, strings that the machine reads character by character,
and large constants among many small ones that stay in use. -/
set_option Elab.async false

def nat := mkConst ``Nat
def str := mkConst ``String

/-- Memory of the process in kB, without files. -/
def used : IO Nat := do
  let lines := (← IO.FS.readFile "/proc/self/status").splitOn "\n"
  let kB (key : String) := match lines.find? (·.startsWith key) with
    | some line => (line.toList.filter Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0
    | none => 0
  return kB "RssAnon" + kB "VmSwap"

/-- Evaluate `term i` in an environment with one more declaration. -/
def evaluate (env : Environment) (d : Nat → Declaration) (term : Nat → Expr) (value : Nat → Nat) (i : Nat) : IO Unit := do
  match env.addDeclCore 0 1000 (d i) none with
  | .error _ => throw (IO.userError "invalid")
  | .ok env =>
    unless (Kernel.whnf env {} (term i)).toOption == some (mkRawNatLit (value i)) do throw (IO.userError "wrong value")

/-- Run a computation several times and look at the memory in use after each time. -/
def watch (what : String) (rounds limit : Nat) (run : Nat → IO Unit) : IO Unit := do
  let before ← used
  let mut most := 0
  for i in [0:rounds] do
    run i
    most := max most (← used)
  IO.println s!"{what}: {if most < before + limit then "bounded" else "growing"}"

/-- A type with 180 constructors, so that the rules of its recursor have 180 · 180 binders. -/
def ctors := 180
def enum (i : Nat) : Name := .num `enum i
def enumType (i : Nat) : Declaration :=
  let ctors := (List.range ctors).map fun j => { name := .num (enum i) j, type := mkConst (enum i) }
  .inductDecl [] 0 [{ name := enum i, type := mkSort 1, ctors }] false
/-- The number of the constructor `i % ctors`, plus one. -/
def enumTerm (i : Nat) : Expr :=
  let minors := (Array.range ctors).map mkRawNatLit
  mkNatAdd (mkAppN (mkConst (enum i ++ `rec) [1])
    (#[mkLambda `x .default (mkConst (enum i)) nat] ++ minors ++ #[mkConst (.num (enum i) (i % ctors))])) (mkNatLit 1)

/-- `match s with | ⟨_, _⟩ => 1` -/
def one (s : Expr) : Expr :=
  mkAppN (mkConst ``String.rec [1]) #[mkLambda `s .default str nat, mkLambda `b .default (mkConst ``ByteArray)
    (mkLambda `h .default (mkApp (mkConst ``ByteArray.IsValidUTF8) (mkBVar 0)) (mkRawNatLit 1)), s]
def list := mkApp (mkConst ``List [0]) str
/-- 20 strings with 20,000 characters. -/
def texts (i : Nat) : Declaration := .defnDecl
  { name := .num `text i, levelParams := [], type := list, hints := .regular 1, safety := .safe,
    value := (List.range 20).foldl (fun l j => mkApp3 (mkConst ``List.cons [0]) str (mkStrLit ("".pushn 'x' 20000 ++ toString (20 * i + j))) l)
      (mkApp (mkConst ``List.nil [0]) str) }
/-- The number of strings, after a look at each of them, plus one. -/
def textTerm (i : Nat) : Expr :=
  mkNatAdd (mkAppN (mkConst ``List.rec [1, 0]) #[str, mkLambda `l .default list nat, mkRawNatLit 0,
    mkLambda `s .default str (mkLambda `l .default list (mkLambda `n .default nat (mkNatAdd (one (mkBVar 2)) (mkBVar 0)))),
    mkConst (.num `text i)]) (mkNatLit 1)

/-- A proof of `k < 2^64`, a tree with `2^depth` leaves. -/
def proof (k depth : Nat) : Expr :=
  let lt := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) (mkNatLit k) (mkNatLit (2 ^ 64))
  let rec go : Nat → Nat → Expr
    | 0, x => mkApp (mkLambda `x .default nat <| mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (k + 1)) (mkNatLit (2 ^ 64))
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))) (mkNatLit x)
    | d + 1, x => mkApp3 (mkConst ``And.left) lt lt (mkApp4 (mkConst ``And.intro) lt lt (go d (2 * x)) (go d (2 * x + 1)))
  go depth 1
def bound := mkNatLit (2 ^ 64)
def large (i : Nat) : Declaration := .defnDecl
  { name := .num `large i, levelParams := [], type := mkApp (mkConst ``Fin) bound, hints := .regular 1, safety := .safe,
    value := mkApp3 (mkConst ``Fin.mk) bound (mkNatLit i) (proof i 13) }
def largeTerm (i : Nat) : Expr := mkNatAdd (mkApp2 (mkConst ``Fin.val) bound (mkConst (.num `large i))) (mkNatLit 1)

def size := 20000
def small (i : Nat) : Name := .num `small i

run_cmd do
  let env ← getEnv
  watch "rules" 100 200000 (evaluate env enumType enumTerm (· % ctors + 1))
  watch "strings" 40 200000 (evaluate env texts textTerm fun _ => 21)
  let mut env := env
  for i in [0:size] do
    let d := .defnDecl { name := small i, levelParams := [], type := nat, value := mkRawNatLit i, hints := .regular 1, safety := .safe }
    match env.addDeclCore 0 0 d none with
    | .ok e => env := e
    | .error _ => throwError "invalid"
  let mut sums := (Array.range size).map fun i => mkConst (small i)
  while sums.size > 1 do
    sums := (Array.range ((sums.size + 1) / 2)).map fun i =>
      if h : 2 * i + 1 < sums.size then mkApp2 (mkConst ``Nat.add) sums[2 * i] sums[2 * i + 1] else sums.back!
  unless (Kernel.whnf env {} sums[0]!).toOption == some (mkRawNatLit (size * (size - 1) / 2)) do throwError "wrong sum"
  watch "among small constants" 100 200000 (evaluate env large largeTerm (· + 1))
