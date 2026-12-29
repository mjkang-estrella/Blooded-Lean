import Lean
/-! Lean needs few heartbeats for these theorems. Work that it does not do, or
does not count, must not use up the limit. -/
open Lean Meta

def many (c : Name) (n step : Nat) (args : List Expr := []) : Expr × Expr := Id.run do
  let tt := mkConst ``Bool.true
  let mut p := mkConst ``True
  let mut h := mkConst ``True.intro
  for i in [0:n] do
    let q := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkAppN (mkConst c) args.toArray) (mkRawNatLit (i * step))) tt
    h := mkApp4 (mkConst ``And.intro) q p (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt) h
    p := mkApp2 (mkConst ``And) q p
  return (p, h)
def test (c : Name) (n step : Nat) (args : List Expr := []) : MetaM Unit := do
  let (p, h) := many c n step args
  addDecl (.thmDecl { name := c ++ `all, levelParams := [], type := p, value := h })

/-! The indices of the casts agree, because they only differ in a proof. -/
def long : Nat → (n : Nat) → n ≤ n + 1 → Nat
  | 0, a, _ => a
  | n+1, a, _ => long n ((a*3+1) % 1000003) (Nat.le_succ _)
theorem h1 (n : Nat) : n ≤ n + 1 := Nat.le_succ _
theorem h2 (n : Nat) : n ≤ n + 1 := Nat.le_add_right _ _
theorem same (n : Nat) : long 250000 n (h1 n) = long 250000 n (h2 n) := rfl
noncomputable def moved (n : Nat) : Bool := @Eq.rec Nat (long 250000 n (h1 n)) (fun _ _ => Bool) true (long 250000 n (h2 n)) (same n)
set_option maxHeartbeats 400 in
run_meta test ``moved 20 1

/-! Long numbers. -/
def B : Nat := 4052555153018976267 ^ 1000000 + 2
def remainder (n : Nat) : Bool := Nat.ble (B % (n + 1)) n
set_option maxHeartbeats 100 in
run_meta test ``remainder 100 1000003
def bounded : Nat → Nat → Bool
  | 0, _ => true
  | n+1, a => (B.ble (a + n)).not && bounded n a
set_option maxHeartbeats 1000 in
run_meta test ``bounded 10 1000003 [mkRawNatLit 1000]
