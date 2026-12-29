/-! False statements that hold with the auxiliary definition of the example
before, which has the same name. -/
set_option Elab.async false

def value (n : Nat) : Nat := n.rec 0 fun _ r => r + 1

example : (match value 1 with | 0 => 3 | 1 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 1 => 3 | 0 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 2 => 3 | 1 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 2 => 3 | 0 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 1 => 5 | 0 => 3 | _ => 7) = 3 := by decide +kernel
example : (match value 1 with | 0 => 5 | 1 => 3 | _ => 7) = 3 := by decide +kernel
