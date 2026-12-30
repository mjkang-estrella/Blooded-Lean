import Lean
open Lean

/-! Chains of small definitions with casts. Some casts are only decided where the definition is
expanded, because their types are arguments. But the code for one entry must not contain a
long chain. `scripts/test.py` has a limit for the steps. -/

def z := 0
def step (a : Nat) (next : Nat → Nat) (n : Nat) : Nat := bif Nat.beq n a then a else next n
def size := 400
def entry (i : Nat) : Name := .num `entry i

run_cmd do
  let nat := mkConst ``Nat
  let mut env ← getEnv
  for j in [0:size + 1] do
    let i := size - j
    let one := mkConst ``z
    let motive := mkLambda `b .default nat (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) nat one (mkBVar 0)) nat)
    let body := if j == 0 then mkRawNatLit 0 else
      mkApp6 (mkConst ``Eq.rec [1, 1]) nat one motive
        (mkApp3 (mkConst ``step) (mkRawNatLit (3 * i)) (mkConst (entry (i + 1))) (mkBVar 0)) one
        (mkApp2 (mkConst ``Eq.refl [1]) nat one)
    let d := .defnDecl { name := entry i, levelParams := [], type := mkForall `n .default nat nat,
                         value := mkLambda `n .default nat body, hints := .regular (UInt32.ofNat (j + 2)), safety := .safe }
    match env.addDeclCore 0 1000 d none with
    | .ok e => env := e
    | .error _ => throwError "invalid"
  for i in [0:size] do
    let k := i + (7 * i) % (size - i)
    let n := 3 * k + (if i % 5 == 0 then 1 else 0)
    let some (.lit (.natVal v)) := (Kernel.whnf env {} (mkNatAdd (mkApp (mkConst (entry i)) (mkRawNatLit n)) (mkNatLit 1))).toOption
      | throwError "no value"
    unless v == (if i % 5 == 0 then 0 else n) + 1 do throwError "wrong value"

def last {α β : Type} (h : α = β) (x : α) : β := match h with | rfl => x
run_cmd
  for j in [0:81] do
    let next := mkIdent (if j == 0 then `last else .mkSimple s!"cast{j - 1}")
    Elab.Command.elabCommand (← `(def $(mkIdent (.mkSimple s!"cast{j}")) {α β : Type} (h : α = β) (x : α) : β :=
      match h with | rfl => $next rfl x))

def slow : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => slow n ((a * 31 + n) % 1000003)
example : Nat.beq (cast80 (rfl : Nat = Nat) (slow 2000 1)) (slow 2000 1) = true := by decide +kernel
example : Nat.beq (cast80 (rfl : Nat = Nat) (slow 2000 2)) 0 = false := by decide +kernel

/-- Every structure takes its functions from the one before. The first one casts. -/
structure Functions where
  f : Nat → Nat
  g : ∀ {α β : Type}, α = β → α → β
def functions0 : Functions := ⟨cast0 (rfl : Nat = Nat), cast0⟩
run_cmd
  for i in [0:25] do
    let last := mkIdent (.mkSimple s!"functions{i}")
    Elab.Command.elabCommand (← `(def $(mkIdent (.mkSimple s!"functions{i + 1}")) : Functions := ⟨$(last).f, $(last).g⟩))
example : Nat.beq (functions25.f (slow 2000 3)) 0 = false := by decide +kernel
example : Nat.beq (functions25.g (rfl : Nat = Nat) (slow 2000 3)) 0 = false := by decide +kernel
