import Lean
open Lean

/-! A caller can keep the result of a computation for longer than a file that an earlier
one read. The name of a constant in the result must not come from that file. -/

/-- A term that is saved to a file: `List.length [true, false] + 1`. -/
def saved : Expr := mkNatAdd (mkApp2 (mkConst ``List.length [0]) (mkConst ``Bool) (toExpr [true, false])) (mkNatLit 1)
/-- `1 + 2 ≤ 5`, which has nothing to do with the file. -/
def other : Expr := mkApp2 (mkConst ``Nat.ble) (mkNatAdd (mkNatLit 1) (mkNatLit 2)) (mkNatLit 5)

unsafe def scenario (env : Environment) : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let file := dir / "term"
    discard <| CompactedRegion.save file `Term saved #[] none
    let result ← IO.mkRef saved
    let region ← do
      let (e, region) ← CompactedRegion.read (α := Expr) file #[]
      discard <| IO.ofExcept ((Kernel.whnf env {} e).mapError fun _ => "error")
      pure region
    result.set (← IO.ofExcept ((Kernel.whnf env {} other).mapError fun _ => "error"))
    region.free
    IO.println s!"1 + 2 ≤ 5 is {← result.get}"
    (← IO.getStdout).flush

#eval show Elab.Command.CommandElabM Unit from do unsafe scenario (← getEnv)
