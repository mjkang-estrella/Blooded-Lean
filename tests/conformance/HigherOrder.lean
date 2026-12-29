-- Constructors, primitives, projections and recursors as first class values; partial and over application.
set_option linter.unusedVariables false
def comp (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)
def twice (f : α → α) : α → α := comp f f
def flip' (f : α → β → γ) : β → α → γ := fun b a => f a b
def curry' (f : α × β → γ) : α → β → γ := fun a b => f (a, b)
def uncurry' (f : α → β → γ) : α × β → γ := fun p => f p.1 p.2
def S' (x : α → β → γ) (y : α → β) (z : α) : γ := x z (y z)
def K' (x : α) (_ : β) : α := x
abbrev Church := (Nat → Nat) → Nat → Nat
def cz : Church := fun _ x => x
def cs (n : Church) : Church := fun f x => f (n f x)
def cadd (m n : Church) : Church := fun f x => m f (n f x)
def cmul (m n : Church) : Church := fun f => m (n f)
def cexp (m n : (α → α) → α → α) (_ : Unit) : (α → α) → α → α := fun f x => m (n f) x
def ofNat : Nat → Church | 0 => cz | n+1 => cs (ofNat n)
def toNat (n : Church) : Nat := n Nat.succ 0
def applyAll (fs : List (Nat → Nat)) (x : Nat) : List Nat := fs.map (· x)
def code (l : List Nat) : Nat := l.foldl (fun a x => 1000 * a + x) 1
def compose (fs : List (Nat → Nat)) : Nat → Nat := fs.foldr (fun f g x => f (g x)) id
structure Alg where
  zero : Nat
  op : Nat → Nat → Nat
  un : Nat → Nat := fun x => x
def Alg.fold (a : Alg) (xs : List Nat) : Nat := xs.foldr (fun x r => a.op (a.un x) r) a.zero
def xs : List Nat := [6, 2, 9, 4]
def pick : Nat → (Nat → Nat → Nat)
  | 0 => Nat.add | 1 => Nat.mul | 2 => Nat.sub | 3 => Nat.pow | 4 => Nat.mod
  | _ => fun _ _ => 42

example : (List.map Nat.succ [1, 2, 3]).foldl Nat.add 0 = 9 := by decide +kernel
example : ([Nat.add 3, Nat.mul 3, Nat.sub 3, Nat.pow 3, Nat.div 30, Nat.shiftLeft 3].foldl (fun a f => 100 * a + f 2) 0) = 50601091512 := by decide +kernel
example : code (applyAll [Nat.succ, Nat.pred, Nat.log2, Nat.add 5, (Nat.sub · 5), (Nat.sub 5 ·), Nat.gcd 6] 8) = 1009007003013003000002 := by decide +kernel
example : xs.foldr Nat.sub 0 = 6 := by decide +kernel
example : xs.foldl Nat.sub 30 = 9 := by decide +kernel
example : code (List.zipWith Nat.xor xs [1, 2, 3, 4]) = 1007000010000 := by decide +kernel
example : ((List.zipWith Prod.mk xs [1, 2, 3, 4]).foldl (fun a p => a * 3 + p.fst * p.snd) 0) = 295 := by decide +kernel
example : code ((List.zip xs [1, 2, 3, 4]).map Prod.snd) = 1001002003004 := by decide +kernel
example : code ((xs.map (Prod.mk 7)).map Prod.fst) = 1007007007007 := by decide +kernel
example : code (([[1], [2, 3], []].map (List.cons 7)).map List.length) = 1002003001 := by decide +kernel
example : (((xs.map some).map (Option.map Nat.succ)).map (Option.getD · 0)).foldl Nat.add 0 = 25 := by decide +kernel
example : (xs.map (Nat.ble 5)).foldr and true = false := by decide +kernel
example : (xs.map (Nat.ble 5)).foldr or false = true := by decide +kernel
example : (xs.map (Nat.beq 9)).foldl xor false = true := by decide +kernel
example : twice twice Nat.succ 0 = 4 := by decide +kernel
example : twice twice (twice Nat.succ) 0 = 8 := by decide +kernel
example : ((twice (α := Nat → Nat) twice (Nat.add 3)) 1) = 13 := by decide +kernel
example : comp (Nat.add 1) (Nat.mul 2) 10 = 21 := by decide +kernel
example : flip' Nat.sub 3 10 = 7 := by decide +kernel
example : flip' (flip' Nat.sub) 3 10 = 0 := by decide +kernel
example : flip' (flip' Nat.sub) 10 3 = 7 := by decide +kernel
example : curry' (uncurry' Nat.pow) 2 10 = 1024 := by decide +kernel
example : uncurry' (curry' Prod.fst) (3, 4) = 3 := by decide +kernel
example : S' Nat.add Nat.succ 5 = 11 := by decide +kernel
example : (S' (β := Nat → Nat) K' K' 17) = 17 := by decide +kernel
example : (S' (β := Nat → Nat) (K' (S' Nat.add)) K' 9 2) = 11 := by decide +kernel
example : toNat (cadd (ofNat 3) (ofNat 4)) = 7 := by decide +kernel
example : toNat (cmul (ofNat 6) (ofNat 7)) = 42 := by decide +kernel
example : toNat (cmul (ofNat 6) (cs cz)) = 6 := by decide +kernel
example : cexp (ofNat 3) (ofNat 2) () Nat.succ 0 = 6 := by decide +kernel
example : (compose [Nat.succ, Nat.mul 2, (· - 3)]) 10 = 15 := by decide +kernel
example : (compose (List.replicate 50 (· + 2))) 1 = 101 := by decide +kernel
example : compose [] 5 = 5 := by decide +kernel
example : (Alg.fold ⟨0, Nat.add, fun x => x⟩ xs) = 21 := by decide +kernel
example : (Alg.fold { zero := 1, op := Nat.mul } xs) = 432 := by decide +kernel
example : (Alg.fold { zero := 1, op := fun a b => a + 2 * b, un := Nat.succ } xs) = 109 := by decide +kernel
example : (({ zero := 3, op := Nat.mul } : Alg).un 4) = 4 := by decide +kernel
example : (([Alg.zero, fun a => a.op 5 6, fun a => a.un 9].map fun f => f { zero := 3, op := Nat.mul }).foldl (fun a x => 100 * a + x) 0) = 33009 := by decide +kernel
example : (code ((List.range 6).map fun i => pick i 7 3)) = 1010021004343001042 := by decide +kernel
example : ((pick 0 |> flip') 4 5) = 9 := by decide +kernel
example : ((fun f : Nat → Nat → Nat => f 2) (pick 3) 11) = 2048 := by decide +kernel
example : ((fun (f : (Nat → Nat) → Nat) => f fun x => x * x) (fun g => g 3 + g 4)) = 25 := by decide +kernel
example : ((fun (f : (Nat → Nat) → Nat → Nat) => f (f Nat.succ) 5) (fun g x => g (g x))) = 9 := by decide +kernel
example : ((if 3 < 4 then Nat.add else Nat.mul) 5 6) = 11 := by decide +kernel
example : ((match xs with | [] => Nat.add | x :: _ => fun a b => a * b + x) 5 6) = 36 := by decide +kernel
example : (((fun x y z => x + 10 * y + 100 * z) 1 2) 3) = 321 := by decide +kernel
example : ((fun x => fun y => fun x => x + 10 * y) 1 2 3) = 23 := by decide +kernel
example : ((fun p : (Nat → Nat) × (Nat → Nat) => p.1 (p.2 3)) (Nat.succ, Nat.mul 5)) = 16 := by decide +kernel
example : ((Nat.rec (motive := fun _ => Nat → Nat) id (fun _ f => Nat.succ ∘ f) 9) 100) = 109 := by decide +kernel
example : ((Nat.succ, Nat.pred).2) 100 = 99 := by decide +kernel
example : ((some Nat.succ).getD id) 5 = 6 := by decide +kernel
example : ((none : Option (Nat → Nat)).getD id) 5 = 5 := by decide +kernel
example : ((Function.const Nat Nat.succ) 3) 4 = 5 := by decide +kernel
example : Function.uncurry Nat.add (3, 4) = 7 := by decide +kernel
example : (Function.comp Nat.succ ∘ Function.comp Nat.succ) (Nat.mul 3) 4 = 14 := by decide +kernel
example : ((Nat.add <| 3) <| 4) = 7 := by decide +kernel
example : (List.foldl (fun f x => fun y => f (x + y)) id xs 0) = 21 := by decide +kernel
example : (List.foldr (fun x f y => f (2 * y + x)) id xs 0) = 78 := by decide +kernel
example : ((List.map (fun (f, x) => f x) [(Nat.succ, 1), (Nat.pred, 10), ((3 - ·), 1)]).foldl (fun a x => 100 * a + x) 0) = 20902 := by decide +kernel
example : twice twice Nat.succ 0 = 4 := rfl
example : toNat (cmul (ofNat 3) (ofNat 4)) = 12 := rfl
example : (S' (β := Nat → Nat) K' K' 17) = 17 := rfl
example : (compose [Nat.succ, Nat.mul 2]) 10 = 21 := rfl
example : flip' Nat.sub 3 10 = 7 := by decide
example : xs.foldr Nat.sub 0 = 6 := by decide
