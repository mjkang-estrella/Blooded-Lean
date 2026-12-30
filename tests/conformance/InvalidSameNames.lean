/-! False statements that hold with the auxiliary definition of the example
before, which has the same name. -/
set_option Elab.async false

-- `value 1 = 1`. The translation of this function is used again.
def value (n : Nat) : Nat := n.rec 0 fun k r => (r * 3 + k * 5 + (r + k) * (r + 2) + (k + 1) * (r + 1)) % 1000

example : (match value 1 with | 0 => 3 | 1 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 1 => 3 | 0 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 2 => 3 | 1 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 2 => 3 | 0 => 5 | _ => 7) = 5 := by decide +kernel
example : (match value 1 with | 1 => 5 | 0 => 3 | _ => 7) = 3 := by decide +kernel
example : (match value 1 with | 0 => 5 | 1 => 3 | _ => 7) = 3 := by decide +kernel
-- Without a difference the translation is used again.
example : value 7 = 1 := by decide +kernel
example : value 8 = 1 := by decide +kernel
