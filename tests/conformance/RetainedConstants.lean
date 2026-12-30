import Lean
open Lean

/-! Constants of temporary environments do not stay in memory either, though a later
check can use the same machine. Their proofs are large but not part of the code. -/
set_option Elab.async false

def nat := mkConst ``Nat
/-- A proof of `k < 2^64`, a tree with `2^depth` leaves. -/
def proof (k depth : Nat) : Expr :=
  let lt := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) (mkNatLit k) (mkNatLit (2 ^ 64))
  let rec go : Nat → Nat → Expr
    | 0, x => mkApp (mkLambda `x .default nat <| mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (k + 1)) (mkNatLit (2 ^ 64))
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))) (mkNatLit x)
    | d + 1, x => mkApp3 (mkConst ``And.left) lt lt (mkApp4 (mkConst ``And.intro) lt lt (go d (2 * x)) (go d (2 * x + 1)))
  go depth 1

/-- Memory of the process in kB, without files. -/
def used : IO Nat := do
  let lines := (← IO.FS.readFile "/proc/self/status").splitOn "\n"
  let kB (key : String) := match lines.find? (·.startsWith key) with
    | some line => (line.toList.filter Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0
    | none => 0
  return kB "RssAnon" + kB "VmSwap"

run_cmd do
  let env ← getEnv
  let fin := mkApp (mkConst ``Fin) (mkNatLit (2 ^ 64))
  let run (i : Nat) : IO Unit := do
    let n := Name.num `large i
    let value := mkApp3 (mkConst ``Fin.mk) (mkNatLit (2 ^ 64)) (mkNatLit i) (proof i 13)
    match env.addDeclCore 0 1000 (.defnDecl { name := n, levelParams := [], type := fin, value, hints := .regular 1, safety := .safe }) none with
    | .error _ => throw (IO.userError "invalid")
    | .ok env =>
      let e := mkNatAdd (mkApp2 (mkConst ``Fin.val) (mkNatLit (2 ^ 64)) (mkConst n)) (mkNatLit 1)
      -- With more than one thread, several machines keep the same constant.
      let tasks := (List.range (i % 2 * 2 + 1)).map fun _ => Task.spawn (prio := .dedicated) fun _ =>
        (List.range 40).map fun _ => (Kernel.whnf env {} e).toOption
      for t in tasks do for r in t.get do unless r == some (mkRawNatLit (i + 1)) do throw (IO.userError "wrong value")
  for i in [0:20] do run i
  let before ← used
  for i in [20:110] do run i
  let after ← used
  -- The constants take more than 500 MB in total.
  IO.println s!"{if after < before + 200000 then "bounded" else "growing"}"
