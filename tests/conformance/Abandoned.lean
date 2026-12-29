/-! Declined runs between finished ones, with long numbers and suspended lists. -/
def B : Nat := 1 <<< 20000000
def z (a : Nat) : Nat := (B + a) % 1 + a
def g : Nat → Nat → Nat
 | 0, a => if a % 3 = 0 then z a else a
 | n+1, a => g n (a+1)
def down : Nat → Nat := WellFounded.fix (measure id).wf fun n ih =>
  if h : n = 0 then 7 else ih (n - 1) (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos)
structure P where (a b : Nat) (f : Nat → Nat) (l : List Nat)
def M : Nat := 1 <<< 20000
def big (n : Nat) : Nat := (M + n) * (M + 2 * n + 1)
def med (n : Nat) : Nat := (1 <<< 4000) + n * (1 <<< 700) + n
def fib2 : Nat → Nat → Nat
 | 0, s => s
 | 1, s => s + 1
 | n+2, s => fib2 (n+1) (g 2 s) + fib2 n (g 2 (g 2 s))
def build (f : Nat → Nat) : Nat → List Nat
 | 0 => []
 | n+1 => f n :: build f n
def tot : List Nat → Nat
 | [] => 0
 | x :: xs => z ((x + tot xs) % 99991)
def add3 (a b c : Nat) : Nat := g 1 a + b * c
def bad (k n : Nat) : Nat := if n % 5 = k % 5 then down (n % 4) else g 2 n
def mkP (n : Nat) : P := ⟨g 2 n, bad 1 n, add3 n (g 1 n), build (bad n) 9⟩
def stepP (p : P) : P := ⟨p.b, g 1 p.a, fun x => p.f (x + 1) % 5003, p.l.reverse⟩
def iterP : Nat → P → P
 | 0, p => p
 | n+1, p => iterP n (stepP p)
def L3 : List Nat := (build (fun i => med (i * i)) 10).map (fun x => x / 3 + 1)
def P1 : P := iterP 5 (mkP 11)
def P2 : P := iterP 3 P1
def N1 : Nat := big (g 3 4)
def N2 : Nat := N1 * N1 + tot L3
noncomputable def all : Nat := (fib2 12 (N2 / ((tot P2.l) + 1)))
theorem t : Nat.ble 0 all = true := by decide +kernel

