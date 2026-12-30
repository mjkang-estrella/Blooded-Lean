import Lean
open Lean

/-! The machine prepares itself at the depth and with the heartbeats that are left
where Lean uses it first. If that exceeds a limit, the kernel goes on alone. -/

def nat := mkConst ``Nat
/-- `2 * 3 + 1 = 7` with a proof below `n` applications of `id`. -/
def statement (n : Nat) : Declaration := Id.run do
  let e := mkNatAdd (mkNatMul (mkNatLit 2) (mkNatLit 3)) (mkNatLit 1)
  let type := mkApp3 (mkConst ``Eq [1]) nat e (mkNatLit 7)
  let mut value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit 7)
  for _ in [0:n] do value := mkApp2 (mkConst ``id [0]) type value
  .thmDecl { name := `t, levelParams := [], type, value }

def attempt (env : Environment) (heartbeats depth n : Nat) : String :=
  match env.addDeclCore heartbeats.toUSize depth.toUSize (statement n) none with
  | .ok _ => "ok"
  | .error .deterministicTimeout => "timeout"
  | .error .deepRecursion => "deep"
  | .error _ => "error"

run_cmd do
  let env ← getEnv
  let run (h r n : Nat) : String := (Task.spawn (prio := .dedicated) fun _ => attempt env h r n).get
  -- The machine needs less depth than the kernel, so the exact limit may differ. The first
  -- attempts are too deep even for the preparation.
  for (limit, least) in [(1, 5), (2, 20)] do
    let results := (List.range (16 * limit)).reverse.map (run 0 limit)
    let deep := (results.takeWhile (· == "deep")).length
    let sound := (results.drop deep).all (· == "ok")
    IO.println s!"depth {16 * limit}: {sound && deep ≥ 4 && 16 * limit - deep ≥ least}"
  IO.println s!"heartbeats: {[10, 50, 5000].map fun h => run h 0 0}"
