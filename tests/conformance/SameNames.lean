/-! Every example starts from the same environment, so auxiliary definitions of
different examples have the same name. Translations of earlier ones must not
be used again. -/
set_option Elab.async false

def fold (f : Nat → Nat) (n : Nat) : Nat := n.rec 0 fun k r => (r + f k) % 1000
def pick (b : Bool) (x y : Nat) : Nat := match b with | true => x | false => y

example : fold (fun n => match n with | 0 => 3 | 1 => 5 | _ => 7) 10 = 64 := by decide +kernel
example : fold (fun n => match n with | 1 => 3 | 0 => 5 | _ => 7) 11 = 71 := by decide +kernel
example : fold (fun n => match n with | 1 => 3 | 2 => 5 | _ => 7) 12 = 78 := by decide +kernel
example : fold (fun n => match n with | 2 => 3 | 1 => 5 | 0 => 1 | _ => 7) 13 = 79 := by decide +kernel
example : fold (fun n => match n, n + 1 with | 0, _ => 3 | _, 4 => 5 | _, _ => 7) 10 = 64 := by decide +kernel
example : fold (fun n => match n, n + 1 with | _, 4 => 3 | 0, _ => 5 | _, _ => 7) 11 = 71 := by decide +kernel

example : (match pick true 1 2 with | 1 => 10 | _ => 20) = 10 := by decide +kernel
example : (match pick true 1 2 with | 2 => 10 | _ => 20) = 20 := by decide +kernel
example : (match pick true 1 2 with | 0 => 10 | _ => 20) = 20 := by decide +kernel

-- The same constants again, now without a difference.
example : pick (fold (fun n => n) 50 == 225) 1 2 = 1 := by decide +kernel
example : pick (fold (fun n => n) 50 == 226) 1 2 = 2 := by decide +kernel
theorem first : fold (fun n => n) 60 = 770 := by decide +kernel
theorem second : fold (fun n => n) 70 = 415 := by decide +kernel
