import Lean
open Lean

/-! Like FreedRegions, but machines of the freed module are still being deleted when a
check of another thread ends. That thread must not unmap the file. -/
def size := 3000
def work := 200
def c (i : Nat) : Name := .num `secret i
def natT := mkConst `Nat
def boolT := mkConst `Bool
def arrow (a b : Expr) := mkForall `a .default a b
def ind (n : Name) (cs : List (Name × Expr)) : Declaration :=
  .inductDecl [] 0 [{ name := n, type := mkSort 1, ctors := cs.map fun (n, t) => { name := n, type := t } }] false
def defn (n : Name) (t v : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .regular 1, safety := .safe }
def lam (a b : Expr) := mkLambda `a .default a b

unsafe def build (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let mut env := (← mkEmptyEnvironment).setMainModule `Foo
  let add := defn `Nat.add (arrow natT (arrow natT natT)) <| lam natT <| lam natT <|
    mkAppN (mkConst `Nat.rec [1]) #[lam natT natT, mkBVar 1, lam natT (lam natT (mkApp (mkConst `Nat.succ) (mkBVar 0))), mkBVar 0]
  for d in [ind `Nat [(`Nat.zero, natT), (`Nat.succ, arrow natT natT)], ind `Bool [(`Bool.false, boolT), (`Bool.true, boolT)], add] ++
      (List.range size).map fun i => defn (c i) natT (mkRawNatLit i) do
    match env.addDeclCore 0 0 d none with
    | .ok e => env := e
    | .error _ => throw (IO.userError "invalid module")
  writeModule env (dir / "Foo.olean")

/-- The sum of all numbers. -/
def answer (env : Environment) : IO String := do
  let mut es := (Array.range size).map fun i => mkConst (c i)
  while es.size > 1 do
    let mut next := #[]
    for i in [0:es.size / 2] do next := next.push (mkApp2 (mkConst ``Nat.add) es[2*i]! es[2*i+1]!)
    if es.size % 2 == 1 then next := next.push es.back!
    es := next
  match Kernel.whnf env {} es[0]! with | .ok r => return s!"{r}" | .error _ => return "error"

/-- Checks in an environment that stays. -/
def busy (env : Environment) (stop : IO.Ref Bool) : IO Nat := do
  let mut n := 0
  while !(← stop.get) do
    let k := n % 20 + work
    match Kernel.whnf env {} (mkNatAdd (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) (toExpr (List.range k))) (mkNatLit 1)) with
    | .ok (.lit (.natVal r)) => if r != k + 1 then throw (IO.userError "wrong value")
    | _ => throw (IO.userError "error")
    n := n + 1
  return n

unsafe def scenario (env : Environment) (rounds : Nat) : IO Unit := do
  IO.FS.withTempDir fun dir => do
    build dir
    let paths ← searchPathRef.get
    searchPathRef.set (dir :: paths)
    let stop ← IO.mkRef false
    let task ← IO.asTask (prio := .dedicated) (busy env stop)
    let mut answers := #[]
    for _ in [0:rounds] do
      let a ← withImportModules #[{ module := `Foo }] {} answer
      unless answers.contains a do answers := answers.push a
    stop.set true
    discard <| IO.ofExcept task.get
    IO.println s!"{answers}"
    searchPathRef.set paths

#eval show Elab.Command.CommandElabM Unit from do unsafe scenario (← getEnv) 100
