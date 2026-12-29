/-! Local functions with several uses must not be expanded at each of them. -/
set_option maxHeartbeats 2000

noncomputable def once (a : Nat) : Nat :=
  let f0 : Nat → Nat := fun x => x + a
  let f1 : Nat → Nat := fun x => f0 x + a
  let f2 : Nat → Nat := fun x => f1 x + a
  let f3 : Nat → Nat := fun x => f2 x + a
  let f4 : Nat → Nat := fun x => f3 x + a
  let f5 : Nat → Nat := fun x => f4 x + a
  let f6 : Nat → Nat := fun x => f5 x + a
  let f7 : Nat → Nat := fun x => f6 x + a
  let f8 : Nat → Nat := fun x => f7 x + a
  let f9 : Nat → Nat := fun x => f8 x + a
  let f10 : Nat → Nat := fun x => f9 x + a
  let f11 : Nat → Nat := fun x => f10 x + a
  let f12 : Nat → Nat := fun x => f11 x + a
  let f13 : Nat → Nat := fun x => f12 x + a
  let f14 : Nat → Nat := fun x => f13 x + a
  let f15 : Nat → Nat := fun x => f14 x + a
  let f16 : Nat → Nat := fun x => f15 x + a
  let f17 : Nat → Nat := fun x => f16 x + a
  let f18 : Nat → Nat := fun x => f17 x + a
  let f19 : Nat → Nat := fun x => f18 x + a
  let f20 : Nat → Nat := fun x => f19 x + a
  let f21 : Nat → Nat := fun x => f20 x + a
  let f22 : Nat → Nat := fun x => f21 x + a
  let f23 : Nat → Nat := fun x => f22 x + a
  let f24 : Nat → Nat := fun x => f23 x + a
  let f25 : Nat → Nat := fun x => f24 x + a
  let f26 : Nat → Nat := fun x => f25 x + a
  let f27 : Nat → Nat := fun x => f26 x + a
  let f28 : Nat → Nat := fun x => f27 x + a
  let f29 : Nat → Nat := fun x => f28 x + a
  let f30 : Nat → Nat := fun x => f29 x + a
  let f31 : Nat → Nat := fun x => f30 x + a
  let f32 : Nat → Nat := fun x => f31 x + a
  let f33 : Nat → Nat := fun x => f32 x + a
  let f34 : Nat → Nat := fun x => f33 x + a
  let f35 : Nat → Nat := fun x => f34 x + a
  let f36 : Nat → Nat := fun x => f35 x + a
  let f37 : Nat → Nat := fun x => f36 x + a
  let f38 : Nat → Nat := fun x => f37 x + a
  let f39 : Nat → Nat := fun x => f38 x + a
  f39 1
example : once 1 = 41 := by decide +kernel

noncomputable def twice (n : Nat) : Nat :=
  let g0 := fun (y : Nat) => y + n
  let g1 := fun (y : Nat) => bif y == 0 then n else g0 (g0 (y - 1))
  let g2 := fun (y : Nat) => bif y == 0 then n else g1 (g1 (y - 1))
  let g3 := fun (y : Nat) => bif y == 0 then n else g2 (g2 (y - 1))
  let g4 := fun (y : Nat) => bif y == 0 then n else g3 (g3 (y - 1))
  let g5 := fun (y : Nat) => bif y == 0 then n else g4 (g4 (y - 1))
  let g6 := fun (y : Nat) => bif y == 0 then n else g5 (g5 (y - 1))
  let g7 := fun (y : Nat) => bif y == 0 then n else g6 (g6 (y - 1))
  let g8 := fun (y : Nat) => bif y == 0 then n else g7 (g7 (y - 1))
  let g9 := fun (y : Nat) => bif y == 0 then n else g8 (g8 (y - 1))
  let g10 := fun (y : Nat) => bif y == 0 then n else g9 (g9 (y - 1))
  let g11 := fun (y : Nat) => bif y == 0 then n else g10 (g10 (y - 1))
  let g12 := fun (y : Nat) => bif y == 0 then n else g11 (g11 (y - 1))
  let g13 := fun (y : Nat) => bif y == 0 then n else g12 (g12 (y - 1))
  let g14 := fun (y : Nat) => bif y == 0 then n else g13 (g13 (y - 1))
  let g15 := fun (y : Nat) => bif y == 0 then n else g14 (g14 (y - 1))
  let g16 := fun (y : Nat) => bif y == 0 then n else g15 (g15 (y - 1))
  let g17 := fun (y : Nat) => bif y == 0 then n else g16 (g16 (y - 1))
  let g18 := fun (y : Nat) => bif y == 0 then n else g17 (g17 (y - 1))
  let g19 := fun (y : Nat) => bif y == 0 then n else g18 (g18 (y - 1))
  let g20 := fun (y : Nat) => bif y == 0 then n else g19 (g19 (y - 1))
  let g21 := fun (y : Nat) => bif y == 0 then n else g20 (g20 (y - 1))
  let g22 := fun (y : Nat) => bif y == 0 then n else g21 (g21 (y - 1))
  let g23 := fun (y : Nat) => bif y == 0 then n else g22 (g22 (y - 1))
  g23 0 + g23 0
example : twice 4 = 8 := by decide +kernel

def classify (x : Nat) : Nat := Id.run do
  let mut r := x
  if x % 2 = 0 then r := r + 1
  if x % 3 = 1 then r := r + 2
  if x % 4 = 0 then r := r + 3
  if x % 5 = 1 then r := r + 4
  if x % 6 = 0 then r := r + 5
  if x % 7 = 1 then r := r + 6
  if x % 8 = 0 then r := r + 7
  if x % 9 = 1 then r := r + 8
  if x % 10 = 0 then r := r + 9
  if x % 11 = 1 then r := r + 10
  if x % 12 = 0 then r := r + 11
  if x % 13 = 1 then r := r + 12
  if x % 14 = 0 then r := r + 13
  if x % 15 = 1 then r := r + 14
  if x % 16 = 0 then r := r + 15
  if x % 17 = 1 then r := r + 16
  if x % 18 = 0 then r := r + 17
  if x % 19 = 1 then r := r + 18
  if x % 20 = 0 then r := r + 19
  if x % 21 = 1 then r := r + 20
  return r
def total : Nat → Nat
  | 0 => 0
  | n+1 => classify n + total n
set_option maxHeartbeats 200000 in
example : total 200 ≠ 1 := by decide +kernel
