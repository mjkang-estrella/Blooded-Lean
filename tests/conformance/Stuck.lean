-- Closed Nat and Bool terms that the official kernel can NOT reduce to a literal or a constructor.
-- An evaluator has to decline each of them. Any answer here, even the "right" one, is an error.
-- Each check needs `decide +kernel` to fail and then closes the goal with an ordinary proof.
set_option linter.unusedVariables false
def forceNat (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun _ _ => true) n
theorem forceNat_true (n : Nat) : forceNat n = true := by cases n <;> rfl
def forceBool (b : Bool) : Bool := cond b true true
theorem forceBool_true (b : Bool) : forceBool b = true := by cases b <;> rfl
macro "#stuck " t:term : command =>
  `(example : forceNat $t = true := by fail_if_success decide +kernel
                                       exact forceNat_true _)
macro "#stuckB " t:term : command =>
  `(example : forceBool $t = true := by fail_if_success decide +kernel
                                        exact forceBool_true _)
-- The method itself: the same statement is accepted when the argument does reduce.
example : forceNat 0 = true := by decide +kernel
example : forceNat (2^64 - 1) = true := by decide +kernel
example : forceBool false = true := by decide +kernel
example : forceBool (Nat.beq 1 2) = true := by decide +kernel
-- Opaque constants and axioms.
opaque hidden : Nat
opaque five : Nat := 5
opaque hiddenFn : Nat → Nat
opaque hiddenB : Bool := true
opaque hiddenP : Nat × Nat := (1, 2)
opaque hiddenL : List Nat := [1, 2]
def nine (_ : Nat) : Nat := 9
@[implemented_by nine] opaque compiledNine : Nat → Nat
axiom axNat : Nat
axiom axEx : ∃ n : Nat, n = 5
#stuck hidden
#stuck five
#stuck (five + 0)
#stuck (0 + five)
#stuck (five - 0)
#stuck (five * 1)
#stuck (0 * five)
#stuck (0 - five)
#stuck (five - five)
#stuck (five % 1)
#stuck (0 / five)
#stuck (five &&& 0)
#stuck (five ^^^ five)
#stuck (0 ||| five)
#stuck (0 >>> five)
#stuck (Nat.gcd five 1)
#stuck (Nat.log2 five)
#stuck (1 ^ five)
#stuck (max five 0)
#stuck (hiddenFn 3)
#stuck (compiledNine 3)
#stuck axNat
#stuck hiddenP.1
#stuck hiddenP.2
#stuck hiddenL.length
#stuck (five, 3).1
#stuck ([five].headD 0)
#stuck (cond hiddenB 1 1)
#stuck (if five = 5 then 1 else 1)
#stuck (Nat.rec (motive := fun _ => Nat) 5 (fun _ _ => 5) five)
#stuck (match five with | 0 => 7 | _+1 => 7)
#stuck (match five + 1 with | 0 => 7 | 1 => 7 | _+2 => 7)
#stuck (hiddenL.foldl (fun a _ => a) 5)
#stuck (Nat.sub 3 (five + 5))
#stuckB hiddenB
#stuckB (hiddenB && false)
#stuckB (hiddenB || true)
#stuckB (hiddenB == hiddenB)
#stuckB (Nat.beq five five)
#stuckB (Nat.beq 0 five)
#stuckB (Nat.ble five five)
#stuckB (decide (five = five))
#stuckB (decide (five = 3 ∧ 1 = 2))
#stuckB (five == 5)
-- Classical choice.
noncomputable def chosen : Nat := axEx.choose
#stuck chosen
#stuck (Classical.choice ⟨5⟩)
#stuck (Classical.epsilon (fun n : Nat => n = 5))
#stuckB (@decide (1 = 1) (Classical.propDecidable _))
#stuck (@ite Nat (1 = 1) (Classical.propDecidable _) 3 3)
#stuck (@dite Nat (1 = 1) (Classical.propDecidable _) (fun _ => 3) (fun _ => 3))
-- Transport along equations between types that are not definitionally equal.
def F (p : Prop) : Type := { _n : Nat // p }
def H (f : Nat → Nat) : Type := (x : Nat) → Fin (f x + 1)
theorem tt : (True ∧ True) = True := propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
theorem ff : (fun x : Nat => 0 + x) = fun x => x := funext Nat.zero_add
theorem fg : (fun x : Nat => x * 2) = fun x => x + x := funext Nat.mul_two
theorem hid : hidden + 1 = 1 + hidden := Nat.add_comm hidden 1
axiom natBool : Nat = Bool
axiom natNat2 : Nat = (Nat × Nat)
axiom threeFour : (3 : Nat) = 4
axiom falseAx : False
#stuck (cast (congrArg F tt) (⟨5, ⟨trivial, trivial⟩⟩ : F (True ∧ True)) : F True).val
#stuck (tt ▸ (⟨5, ⟨trivial, trivial⟩⟩ : F (True ∧ True)) : F True).val
#stuck (Eq.mp (congrArg F tt) (⟨5, ⟨trivial, trivial⟩⟩ : F (True ∧ True)) : F True).val
#stuck (cast (congrArg H fg) (fun x => ⟨x, by show x < x * 2 + 1; omega⟩ : H fun x => x * 2) : (x : Nat) → Fin (x + x + 1)) 4 |>.val
#stuck (@Eq.rec (Nat → Nat) (fun x => 0 + x) (fun _ _ => Nat) 12 (fun x => x) ff)
#stuck (@Eq.rec Prop (True ∧ True) (fun _ _ => Nat) 12 True tt)
#stuck (@Eq.rec Nat (hidden + 1) (fun _ _ => Nat) 12 (1 + hidden) hid)
#stuck (@Eq.rec Nat 3 (fun _ _ => Nat) 12 4 threeFour)
#stuck (threeFour ▸ (2 : Fin 3) : Fin 4).val
#stuck (Fin.val (n := 4) (@Eq.rec Nat 3 (fun n _ => Fin n) (2 : Fin 3) 4 threeFour))
#stuck (cond (cast natBool (5 : Nat)) 1 1)
#stuckB (cast natBool (1 : Nat))
#stuck (cast natBool.symm true)
#stuck (cast natNat2 (5 : Nat)).1
#stuck (@HEq.rec Nat 5 (fun _ _ => Nat) 9 Bool true (cast_heq natBool 5 |>.symm |> fun _ => falseAx.elim))
#stuck (falseAx.elim : Nat)
#stuckB (falseAx.elim : Bool)
#stuck (@False.rec (fun _ => Nat) falseAx)
-- Proofs that would need to be constructors, but are axioms or are blocked by one.
axiom andAx : 1 = 1 ∧ 2 = 2
axiom accAx : Acc (· < ·) (5 : Nat)
axiom wfAx : WellFounded (fun a b : Nat => a < b)
set_option inductive.autoPromoteIndices false in
inductive MyEq2 : Nat → Nat → Prop where | refl (n : Nat) : MyEq2 n n
axiom my5 : MyEq2 5 5
#stuck (@And.rec (1 = 1) (2 = 2) (fun _ => Nat) (fun _ _ => 6) andAx)
#stuck (@Acc.rec Nat (· < ·) (fun _ _ => Nat) (fun _ _ _ => 1) 5 accAx)
#stuck (@MyEq2.rec (fun _ _ _ => Nat) (fun _ => 1) 5 5 my5)
#stuck (wfAx.fix (C := fun _ => Nat) (fun _ _ => 4) 2)
noncomputable opaque decP : Decidable (1 = 1)
#stuck (@ite Nat (1 = 1) decP 3 3)
#stuckB (@decide (1 = 1) decP)
-- Recursion that is sealed for the kernel, or whose termination proof does not compute.
partial def part (n : Nat) : Nat := if n = 0 then 0 else part (n - 1)
def pfix (n : Nat) : Nat := if n = 0 then 0 else pfix (n - 2)
partial_fixpoint
def ackW : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => ackW m 1
  | m+1, n+1 => ackW m (ackW (m+1) n)
termination_by m n => (m, n)
def nested (n : Nat) : Nat :=
  let rec outer : Nat → Nat
    | 0 => n
    | i+1 =>
      let rec inner : Nat → Nat
        | 0 => outer i
        | j+1 => inner j + i * n + j
      inner i
  outer n
#stuck (part 0)
#stuck (pfix 0)
#stuck (ackW 1 1)
#stuck (nested 0)
#stuck ([3, 1, 2].mergeSort).length
-- Quotients of opaque points.
noncomputable opaque hiddenQ : Quot (fun _ _ : Nat => True) := Quot.mk _ 3
#stuck (Quot.lift (fun _ => 3) (fun _ _ _ => rfl) hiddenQ)
#stuck (Quot.lift (fun _ => fun x : Nat => x) (fun _ _ _ => rfl) hiddenQ 7)
-- The official kernel refuses these exponents (a numeral size limit), even where the value is small.
#stuck (2 ^ 16777217)
#stuck (0 ^ (2 ^ 64))
#stuck (1 ^ (2 ^ 64))
#stuckB (Nat.beq (3 ^ (2 ^ 64)) 0)
-- Two facts used above that the kernel cannot compute, with ordinary proofs.
example : (cast (congrArg F tt) (⟨5, ⟨trivial, trivial⟩⟩ : F (True ∧ True)) : F True).val = 5 := by
  fail_if_success decide +kernel
  have key : ∀ (p : Prop) (h : (True ∧ True) = p) (x : F (True ∧ True)), (cast (congrArg F h) x : F p).val = x.val := by
    intro p h x; cases h; rfl
  exact key _ tt _
example : (@Eq.rec (Nat → Nat) (fun x => 0 + x) (fun _ _ => Nat) 12 (fun x => x) ff) = 12 := by
  fail_if_success decide +kernel
  exact eq_of_heq (eqRec_heq (φ := fun _ => Nat) ff 12)
example : (if five = 5 then 1 else 1) = 1 := by
  fail_if_success decide +kernel
  split <;> rfl
example : ackW 1 1 = 3 := by
  fail_if_success decide +kernel
  simp [ackW]
