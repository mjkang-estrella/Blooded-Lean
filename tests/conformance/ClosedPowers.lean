/-! Closed powers and products that are too large to reduce by a divisor are computed once. -/
def w : Nat := 3 ^ 70000
def u : Nat := 7 ^ 66000 * 5 ^ 65537
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

example : sum (fun i => w % (i * 7919 + 100000000003)) 400 = 20552596154737 := by decide +kernel
example : sum (fun i => (w * i + 5) % (i + 3)) 400 = 32961 := by decide +kernel
example : sum (fun i => (w * u + i) % (i * i + 1)) 400 = 10018359 := by decide +kernel
example : sum (fun i => (3 ^ 70000 * (i + 1)) % (2 ^ 61 + i)) 400 = 465795901166523965790 := by decide +kernel
example : sum (fun i => ((i + 2) ^ 5 * u) % (2 ^ 100 + i)) 400 = 261107260560386334841964385085923 := by decide +kernel
example : sum (fun i => u % (i + 1) + w % (i + 2) * (u % (i + 5))) 400 = 3776739 := by decide +kernel
example : sum (fun i => (w ^ 2 + u) % (i * 1000003 + 11)) 400 = 40492308102 := by decide +kernel
example : sum (fun i => (2 ^ 65536 * 2 ^ 65537) % (i + 7)) 400 = 36752 := by decide +kernel
