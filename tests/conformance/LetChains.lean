/-! Long sequences of `let`, where every line depends on the one before. Small definitions
such as `+` must be expanded in the last line like in the first. `scripts/test.py` has a
limit for the steps. -/

def mix : List Nat → Nat → Nat
  | [], x => x
  | y :: l, x =>
    let x := x + y
    let x := (x ^^^ (x >>> 3) + 1) % 65536; let x := (x ^^^ (x >>> 5) + 2) % 65536
    let x := (x ^^^ (x >>> 3) + 3) % 65536; let x := (x ^^^ (x >>> 5) + 4) % 65536
    let x := (x ^^^ (x >>> 3) + 5) % 65536; let x := (x ^^^ (x >>> 5) + 6) % 65536
    let x := (x ^^^ (x >>> 3) + 7) % 65536; let x := (x ^^^ (x >>> 5) + 8) % 65536
    let x := (x ^^^ (x >>> 3) + 9) % 65536; let x := (x ^^^ (x >>> 5) + 10) % 65536
    let x := (x ^^^ (x >>> 3) + 11) % 65536; let x := (x ^^^ (x >>> 5) + 12) % 65536
    let x := (x ^^^ (x >>> 3) + 13) % 65536; let x := (x ^^^ (x >>> 5) + 14) % 65536
    let x := (x ^^^ (x >>> 3) + 15) % 65536; let x := (x ^^^ (x >>> 5) + 16) % 65536
    mix l x

/-- The types of the cast are only known where the function is expanded. -/
def convert (x : Nat) : Nat :=
  let y : Fin (1 + x) := by rw [Nat.add_comm]; exact ⟨x % (x + 1), Nat.mod_lt _ (Nat.succ_pos x)⟩
  let x := y.val
  let x := (x ^^^ (x >>> 3) + 1) % 65536; let x := (x ^^^ (x >>> 5) + 2) % 65536
  let x := (x ^^^ (x >>> 3) + 3) % 65536; let x := (x ^^^ (x >>> 5) + 4) % 65536
  let x := (x ^^^ (x >>> 3) + 5) % 65536; let x := (x ^^^ (x >>> 5) + 6) % 65536
  let x := (x ^^^ (x >>> 3) + 7) % 65536; let x := (x ^^^ (x >>> 5) + 8) % 65536
  let x := (x ^^^ (x >>> 3) + 9) % 65536; let x := (x ^^^ (x >>> 5) + 10) % 65536
  let x := (x ^^^ (x >>> 3) + 11) % 65536; let x := (x ^^^ (x >>> 5) + 12) % 65536
  let x := (x ^^^ (x >>> 3) + 13) % 65536; let x := (x ^^^ (x >>> 5) + 14) % 65536
  let x := (x ^^^ (x >>> 3) + 15) % 65536; let x := (x ^^^ (x >>> 5) + 16) % 65536
  let x := (x ^^^ (x >>> 3) + 17) % 65536; let x := (x ^^^ (x >>> 5) + 18) % 65536
  let x := (x ^^^ (x >>> 3) + 19) % 65536; let x := (x ^^^ (x >>> 5) + 20) % 65536
  x

example : mix (List.range 1000) 1 = 23771 := by decide +kernel
example : convert 1000 = 984 := by decide +kernel
