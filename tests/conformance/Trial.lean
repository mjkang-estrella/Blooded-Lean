import Lean
/-! Lean recognizes the repeated calls below by the terms of their arguments. The
machine does not, and leaves the program to Lean after a while. -/
def step (s : Int × Int) : Int × Int := (-s.2, s.1)
def walk : Nat → Int × Int → Int × Int → Nat
  | 0, s, t => (if s = (0, 1) then 1 else 0) + (if t = (0, 1) then 1 else 0)
  | n + 1, s, t => (walk n (step s) t + walk n s (step t)) % 1000003
theorem walks : walk 40 (1, 0) (0, 1) ≠ 1000004 := by decide +kernel
theorem again : walk 41 (1, 0) (0, 1) ≠ 1000005 := by decide +kernel

/-! Failed attempts of Lean do not count for the limit of the elaborator either, which looks at
allocations. Lean needs 232000 for the first theorem alone. -/
open Lean in
run_meta do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``Nat.beq)
    (mkApp3 (mkConst ``walk) (mkRawNatLit 40) (toExpr ((1, 0) : Int × Int)) (toExpr ((0, 1) : Int × Int))) (mkRawNatLit 1000004)) (mkConst ``Bool.false)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
  let env := (← getEnv).toKernelEnv
  let before ← IO.getNumHeartbeats
  let r ← IO.lazyPure fun _ => env.addDeclCore 0 1000 (.thmDecl { name := `counted, levelParams := [], type, value }) none
  let used := (← IO.getNumHeartbeats) - before
  unless r matches .ok _ do throwError "rejected"
  unless used < 300000 do throwError "{used} heartbeats"
