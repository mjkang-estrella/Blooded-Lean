import Plug
open Lean

/-! A library frees files whose terms the machine has translated. The next computation
has the same terms and other addresses, and must not read the old ones. -/

def term (n : Nat) : Expr :=
  mkNatAdd (mkApp2 (mkConst ``List.length [0]) (mkConst ``Bool) (toExpr [true, false])) (mkRawNatLit n)

unsafe def scenario (env : Environment) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    for i in [1:4] do
      let file := dir / s!"term{i}"
      discard <| CompactedRegion.save file `Term (term i) #[] none
      let region ← do
        let (e, region) ← CompactedRegion.read (α := Expr) file #[]
        IO.println s!"{(Kernel.whnf env {} e).toOption}"
        pure region
      plugFree region
      IO.println s!"{(Kernel.whnf env {} (term 10)).toOption}"

#eval show Elab.Command.CommandElabM Unit from do unsafe scenario (← getEnv)
