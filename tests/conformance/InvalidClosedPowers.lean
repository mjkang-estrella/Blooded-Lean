-- Must be rejected: each sum is one less than stated.
def w : Nat := 3 ^ 70000
def u : Nat := 7 ^ 66000 * 5 ^ 65537
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

example : sum (fun i => w % (i * 7919 + 100000000003)) 400 = 20552596154738 := by decide +kernel
example : sum (fun i => (w * i + 5) % (i + 3)) 400 = 32962 := by decide +kernel
example : sum (fun i => (w * u + i) % (i * i + 1)) 400 = 10018360 := by decide +kernel
example : sum (fun i => (3 ^ 70000 * (i + 1)) % (2 ^ 61 + i)) 400 = 465795901166523965791 := by decide +kernel
example : sum (fun i => ((i + 2) ^ 5 * u) % (2 ^ 100 + i)) 400 = 261107260560386334841964385085924 := by decide +kernel
example : sum (fun i => u % (i + 1) + w % (i + 2) * (u % (i + 5))) 400 = 3776740 := by decide +kernel
example : sum (fun i => (w ^ 2 + u) % (i * 1000003 + 11)) 400 = 40492308103 := by decide +kernel
example : sum (fun i => (2 ^ 65536 * 2 ^ 65537) % (i + 7)) 400 = 36753 := by decide +kernel
