-- Closed terms that contain opaque constants but still reduce, because the opaque part is never needed.
set_option linter.unusedVariables false
opaque hidden : Nat
opaque hiddenFn : Nat → Nat
opaque hiddenB : Bool
opaque hiddenL : List Nat
opaque hiddenP : Nat × Nat
axiom axNat : Nat
def tag : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | _+3 => 4
-- Primitives fall back to their definitions when an operand is not a literal.
example : hidden * 0 = 0 := by decide +kernel
example : hidden ^ 0 = 1 := by decide +kernel
example : Nat.pow 0 (hidden + 1) = 0 := by decide +kernel
example : hidden / 0 = 0 := by decide +kernel
example : 0 % hidden = 0 := by decide +kernel
example : (0 &&& hidden) = 0 := by decide +kernel
example : min 0 hidden = 0 := by decide +kernel
example : Nat.beq (hidden + 1) 0 = false := by decide +kernel
example : Nat.beq 0 (hidden + 1) = false := by decide +kernel
example : Nat.beq (hidden + 5) 3 = false := by decide +kernel
example : Nat.beq 3 (hidden + 5) = false := by decide +kernel
example : Nat.ble 0 hidden = true := by decide +kernel
example : Nat.ble (hidden + 1) 0 = false := by decide +kernel
example : Nat.ble (hidden + 5) 3 = false := by decide +kernel
example : Nat.ble 3 (hidden + 5) = true := by decide +kernel
example : Nat.ble 200 (hidden + 200) = true := by decide +kernel
example : (hidden + 3) * 0 + 4 = 4 := by decide +kernel
example : hiddenFn 7 * 0 = 0 := by decide +kernel
example : axNat * 0 = 0 := by decide +kernel
example : (decide (hidden + 1 = 0)) = false := by decide +kernel
example : (decide (0 = hidden + 1)) = false := by decide +kernel
example : (decide (0 ≤ hidden)) = true := by decide +kernel
example : (decide (hidden < 0)) = false := by decide +kernel
example : (decide (hidden + 4 ≤ 3)) = false := by decide +kernel
example : (decide (3 < hidden + 4)) = true := by decide +kernel
example : (if hidden < 0 then hidden else 5) = 5 := by decide +kernel
example : (if 0 ≤ hidden then 6 else hidden) = 6 := by decide +kernel
-- Weak head normal forms with an opaque tail.
example : tag (hidden + 3) = 4 := by decide +kernel
example : tag (hidden + 9) = 4 := by decide +kernel
example : tag (Nat.succ (Nat.succ (Nat.succ hidden))) = 4 := by decide +kernel
example : ((match hidden + 2 with | 0 => 0 | 1 => 1 | _+2 => 2)) = 2 := by decide +kernel
example : ((match hidden :: hiddenL with | [] => 0 | _ :: _ => 9)) = 9 := by decide +kernel
example : ((match (hidden, 3) with | (_, b) => b)) = 3 := by decide +kernel
example : ((match hiddenP with | (_, _) => 8)) = 8 := by decide +kernel
example : ((match (hiddenL, hiddenP, 4) with | (_, (_, _), n) => n)) = 4 := by decide +kernel
example : [hidden, hidden].length = 2 := by decide +kernel
example : ((List.range 5 |>.map hiddenFn).length) = 5 := by decide +kernel
example : ([hidden, 3] ++ [4]).length = 3 := by decide +kernel
example : (hidden :: hiddenL).isEmpty = false := by decide +kernel
example : ([hidden, 5].tail).headD 0 = 5 := by decide +kernel
example : (some hidden).isNone = false := by decide +kernel
example : (hidden, 5).snd = 5 := by decide +kernel
example : (5, hidden).fst + (hidden, 6).snd = 11 := by decide +kernel
example : ((fun p : Nat × Nat => p.2) (hidden, 5)) = 5 := by decide +kernel
example : ([1, hidden] == [2, hidden]) = false := by decide +kernel
example : (decide ([1, hidden] = [2, hidden])) = false := by decide +kernel
example : (decide ([hidden] = [])) = false := by decide +kernel
example : (decide (1 = 2 ∧ hidden = 3)) = false := by decide +kernel
example : (decide (1 = 1 ∨ hidden = 3)) = true := by decide +kernel
example : ((false && hiddenB)) = false := by decide +kernel
example : ((true || hiddenB)) = true := by decide +kernel
example : ((Nat.beq 1 2 && hiddenB)) = false := by decide +kernel
example : (cond (true || hiddenB) 5 hidden) = 5 := by decide +kernel
example : (Nat.rec (motive := fun _ => Nat) 3 (fun _ _ => 4) (hidden + 1)) = 4 := by decide +kernel
example : (Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 3) (fun _ _ x => x) (hidden + 1) 8) = 8 := by decide +kernel
example : (List.rec (motive := fun _ => Nat) 3 (fun _ _ _ => 4) (hidden :: hiddenL)) = 4 := by decide +kernel
example : (Prod.rec (motive := fun _ => Nat) (fun _ _ => 7) hiddenP) = 7 := by decide +kernel
example : ((fun f : Nat → Nat => f 3) (fun x => (x, hiddenFn x).1)) = 3 := by decide +kernel
example : ((List.zip [1, 2, 3] [hidden, hidden, axNat]).foldl (fun a p => a * 10 + p.1) 0) = 123 := by decide +kernel
example : ((List.replicate 5 hidden).foldl (fun a _ => a + 2) 0) = 10 := by decide +kernel
example : Nat.succ (hidden * 0) = 1 := by decide +kernel
example : (hidden * 0 + 5) - (hiddenFn 3 * 0) = 5 := by decide +kernel
example : 2 ^ (hidden * 0 + 64) = 18446744073709551616 := by decide +kernel
example : (hidden + 2) ^ 0 + (hidden + 2) / 0 = 1 := by decide +kernel
-- Equal opaque terms are related by definitional equality, without any evaluation.
example : hidden = hidden := rfl
example : hidden + 0 = hidden := rfl
example : hidden - 0 = hidden := rfl
example : hidden + 2 = Nat.succ (Nat.succ hidden) := rfl
example : Nat.pred (hidden + 1) = hidden := rfl
example : (fun x => hiddenFn x) 3 = hiddenFn 3 := rfl
example : (hiddenP.1, hiddenP.2) = hiddenP := rfl
example : hidden * 2 = 0 + hidden + hidden := by rw [Nat.mul_comm, Nat.succ_mul, Nat.one_mul, Nat.zero_add]
example : hidden * 0 = 0 := rfl
example : tag (hidden + 3) = 4 := rfl
example : Nat.ble 3 (hidden + 5) = true := rfl
example : (5, hidden).1 = 5 := rfl
