/-! Constants and closed terms in branches and arguments are evaluated once. -/
set_option maxHeartbeats 2000

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

def slow : Nat → Nat
  | 0 => 1
  | n + 1 => slow n + slow n / 1000003 + 1
def big : Nat := slow 3000
def huge : Nat := 3 ^ 200000
def other : List Nat := (List.range 3000).map (· + huge % 7)

def branch (i : Nat) : Nat := if i % 2 = 0 then big else huge
example : sum (fun i => branch i % 5) 2000 = 2000 := by decide +kernel
example : sum (fun i => (if i % 2 = 0 then 3 ^ 200000 else slow 3000) % 5) 2000 = 2000 := by decide +kernel
example : sum (fun i => match i % 3 with | 0 => big % 10 | 1 => huge % 10 | _ => other.length % 10) 3000 = 2000 := by
  decide +kernel

-- The branch that is never taken may be expensive or stuck.
opaque unknown : Nat
def endless : Nat := slow (2 ^ 200000)
example : sum (fun i => if i < 5000 then i % 2 else endless) 1000 = 500 := by decide +kernel
example : sum (fun i => if i < 5000 then i % 2 else unknown) 1000 = 500 := by decide +kernel
example : sum (fun i => (List.cons (i % 2) (if i = 1000 then [endless] else [])).headD unknown) 1000 = 500 := by
  decide +kernel
