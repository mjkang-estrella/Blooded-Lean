import Lean
open Lean

/-! Terms do not stay in memory after their check, even if a later check uses the
same machine. -/
set_option Elab.async false

def nat := mkConst ``Nat
/-- A proof of `k < 2^64` with `2 * n` new nodes. -/
def proof (k n : Nat) : Expr := Id.run do
  let lt := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) (mkNatLit (k + 1)) (mkNatLit (2 ^ 64))
  let mut p := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (k + 1)) (mkNatLit (2 ^ 64))
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  for _ in [0:n] do p := mkApp2 (mkConst ``id [0]) lt p
  return p

/-- Resident memory in kB. -/
def resident : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  let some line := (status.splitOn "\n").find? (·.startsWith "VmRSS") | return 0
  return (line.toList.filter Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0

run_cmd do
  let env ← getEnv
  let run (i : Nat) : IO Unit := do
    let e := mkNatAdd (mkApp2 (mkConst ``Fin.val) (mkNatLit (2 ^ 64))
      (mkApp3 (mkConst ``Fin.mk) (mkNatLit (2 ^ 64)) (mkNatLit i) (proof i 40000))) (mkNatLit 1)
    match Kernel.whnf env {} e with
    | .ok (.lit (.natVal r)) => unless r == i + 1 do throw (IO.userError s!"wrong {r}")
    | _ => throw (IO.userError "error")
  for i in [0:20] do run i
  let before ← resident
  for i in [20:320] do run i
  let after ← resident
  -- The terms take more than 1 GB in total.
  IO.println s!"{if after < before + 300000 then "bounded" else "growing"}"
