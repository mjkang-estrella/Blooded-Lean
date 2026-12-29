/-! Structural recursion with arguments that change. Lean's step function takes
them after the table of earlier values. -/
set_option maxRecDepth 100000

def next : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => next n ((a * a + n) % 1000003)
example : next 3000 5 = 349035 := by decide +kernel

def two : Nat → Nat → Nat → Nat × Nat
  | 0, a, b => (a, b)
  | n + 1, a, b => two n b ((a + 2 * b + n) % 65537)
example : (two 3000 1 2).1 = 30205 := by decide +kernel

def withParameter (m : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => withParameter m f n (f (a + n) % m)
example : withParameter 1009 (· * 3) 2000 4 = 311 := by decide +kernel

def onList : List Nat → Nat → List Nat → List Nat
  | [], a, r => a :: r
  | x :: xs, a, r => onList xs ((a * 31 + x) % 10007) (if x % 2 = 0 then a :: r else r)
example : (onList (List.range 500) 7 []).length = 251 := by decide +kernel
example : (onList (List.range 500) 7 []).headD 0 = 1512 := by decide +kernel

-- The accumulator is a function, and the last step returns one.
def compose : Nat → (Nat → Nat) → Nat → Nat
  | 0, f => f
  | n + 1, f => compose n (fun x => f (x + n) % 257)
example : compose 200 (· * 2) 9 = 240 := by decide +kernel

-- Some cases do not look at the accumulator, others return early.
def search : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, a => if a % 97 = 5 then true else search n (a * 5 % 100003)
example : search 300 1 = true := by decide +kernel
def earlier : Nat → Nat → Nat
  | 0, a => a
  | 1, _ => 1
  | n + 2, a => earlier n (a + 1) + earlier (n + 1) a % 7
example : earlier 20 3 = 37 := by decide +kernel
