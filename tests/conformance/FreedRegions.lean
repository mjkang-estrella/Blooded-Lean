import Lean
open Lean

/-! `withImportModules` unmaps the imported files at its end. No machine may keep
an object of such a file, neither for later checks nor during a check in another
environment. Two files of the same module even have equal addresses. -/

/-- Write a module `Foo` where `secret` is `n`. -/
unsafe def build (dir : System.FilePath) (n : Nat) : IO Unit := do
  IO.FS.createDirAll dir
  withImportModules #[{ module := `Init.Prelude }] {} fun env => do
    let value : DefinitionVal := { name := `secret, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n,
                                   hints := .regular 1, safety := .safe }
    match (env.setMainModule `Foo).addDeclCore 0 0 (.defnDecl value) none with
    | .ok env => writeModule env (dir / "Foo.olean")
    | .error _ => throw (IO.userError "invalid module")

def answer (env : Environment) (n : Nat) : String :=
  let sum := mkNatAdd (mkConst `secret) (mkRawNatLit 1)
  let value := match Kernel.whnf env {} sum with | .ok r => s!"{r}" | .error _ => "error"
  let equal := match Kernel.isDefEq env {} sum (mkRawNatLit n) with | .ok r => s!"{r}" | .error _ => "error"
  s!"secret + 1 is {value}, equal to {n}: {equal}"

/-- Checks in an environment that stays. -/
def busy (env : Environment) (rounds : Nat) : IO Nat := do
  let mut right := 0
  for i in [0:rounds] do
    let list := toExpr (List.range (i % 20))
    let e := mkNatAdd (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) list) (mkNatLit 1)
    if let .ok (.lit (.natVal r)) := Kernel.whnf env {} e then if r == i % 20 + 1 then right := right + 1
  return right

unsafe def scenario (env : Environment) : IO Unit := do
  IO.FS.withTempDir fun dir => do
    build (dir / "1") 1111
    build (dir / "2") 2222
    let paths ← searchPathRef.get
    let load (k : Nat) := do
      searchPathRef.set ((dir / s!"{k}") :: paths)
      withImportModules #[{ module := `Foo }] {} fun env => return answer env 1112
    try
      for k in [1, 1, 2, 1, 2, 2, 1] do IO.println s!"{k}: {← load k}"
      -- The same while other threads use machines of earlier checks.
      let tasks ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) (busy env 2000)
      let mut wrong := 0
      for i in [0:60] do
        let k := i % 2 + 1
        let expected := s!"secret + 1 is {1111 * k + 1}, equal to 1112: {k == 1}"
        if (← load k) != expected then wrong := wrong + 1
      let right ← tasks.mapM fun t => do IO.ofExcept t.get
      IO.println s!"{wrong} wrong, {right}"
    finally searchPathRef.set paths

#eval show Elab.Command.CommandElabM Unit from do unsafe scenario (← getEnv)
