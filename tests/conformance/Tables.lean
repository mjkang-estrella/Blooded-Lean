import Lean
open Lean

/-! Many declarations use the same large table. Its translation has to stay for all of
them, although most of the table is never needed. -/
def size := 100000
def entry (i : Nat) := i * 7919 % 1000003

run_cmd do
  let nat := mkConst ``Nat
  let mut value := mkApp (mkConst ``List.nil [0]) nat
  for i in [0:size] do value := mkApp3 (mkConst ``List.cons [0]) nat (mkNatLit (entry (size - 1 - i))) value
  let table := { name := `table, levelParams := [], type := mkApp (mkConst ``List [0]) nat, value, hints := .abbrev, safety := .safe }
  let .ok env := (← getEnv).addDeclCore 0 0 (.defnDecl table) none | throwError "invalid"
  let mut right : Nat := 0
  for i in [0:100] do
    let e := mkNatAdd (mkApp4 (mkConst ``List.getD [0]) nat (mkConst `table) (mkRawNatLit (10 * i)) (mkRawNatLit 0)) (mkRawNatLit 1)
    if let .ok r := Kernel.whnf env {} e then if r == mkRawNatLit (entry (10 * i) + 1) then right := right + 1
  logInfo m!"{right} right"
