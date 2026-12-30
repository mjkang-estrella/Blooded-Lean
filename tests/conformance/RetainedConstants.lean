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

/-- Resident memory in kB. -/
def resident : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  let some line := (status.splitOn "\n").find? (·.startsWith "VmRSS") | return 0
  return (line.toList.filter Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0

run_cmd do
  let env ← getEnv
  let fin := mkApp (mkConst ``Fin) (mkNatLit (2 ^ 64))
  let run (i : Nat) : IO Unit := do
    let n := Name.num `large i
    let value := mkApp3 (mkConst ``Fin.mk) (mkNatLit (2 ^ 64)) (mkNatLit i) (proof i 13)
    match env.addDeclCore 0 1000 (.defnDecl { name := n, levelParams := [], type := fin, value, hints := .regular 1, safety := .safe }) none with
    | .error _ => throw (IO.userError "invalid")
    | .ok env =>
      match Kernel.whnf env {} (mkNatAdd (mkApp2 (mkConst ``Fin.val) (mkNatLit (2 ^ 64)) (mkConst n)) (mkNatLit 1)) with
      | .ok (.lit (.natVal r)) => unless r == i + 1 do throw (IO.userError s!"wrong {r}")
      | _ => throw (IO.userError "error")
  for i in [0:20] do run i
  let before ← resident
  for i in [20:110] do run i
  let after ← resident
  -- The constants take more than 500 MB in total.
  IO.println s!"{if after < before + 200000 then "bounded" else "growing"}"
