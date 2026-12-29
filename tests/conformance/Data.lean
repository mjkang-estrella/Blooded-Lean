-- Option, Sum, Prod, Sigma, PSigma, Fin, Subtype, Array, Int, BitVec, Char, String.
set_option linter.unusedVariables false
def code (l : List Nat) : Nat := l.foldl (fun a x => 1000 * a + x) 1
example : (some 4).getD 5 = 4 := by decide +kernel
example : (none : Option Nat).getD 5 = 5 := by decide +kernel
example : (((some 4).bind fun x => if x > 3 then some (x * 2) else none).getD 0) = 8 := by decide +kernel
example : (((some 4) <|> (some 5)).getD 0) = 4 := by decide +kernel
example : (((none <|> some 5) : Option Nat).getD 0) = 5 := by decide +kernel
example : (((some 4).map (· + 1) |>.filter (· > 9)).isSome) = false := by decide +kernel
example : (some (some 4)).join.getD 0 = 4 := by decide +kernel
example : (decide (some 4 = some 4)) = true := by decide +kernel
example : (decide (some 4 = none)) = false := by decide +kernel
example : (((some 3 == some 4) || (some 3 == some 3))) = true := by decide +kernel
example : (some 4).elim 0 (· + 1) = 5 := by decide +kernel
example : ((some 4).get rfl) = 4 := by decide +kernel
example : (Sum.inl 4 : Nat ⊕ Bool).isLeft = true := by decide +kernel
example : (((Sum.inr 4 : Bool ⊕ Nat).elim (fun b => cond b 1 0) Nat.succ)) = 5 := by decide +kernel
example : (3, 4).swap.1 = 4 := by decide +kernel
example : (3, true, 5).2.2 = 5 := by decide +kernel
example : ((3, 4).map Nat.succ Nat.pred).2 = 3 := by decide +kernel
example : (decide ((3, 4) = (3, 5))) = false := by decide +kernel
example : (decide (Prod.Lex (· < ·) (· < ·) (3, 4) (3, 5) ∨ (3, 4).1 < 3)) = true := by decide +kernel
example : (⟨3, 2⟩ : (n : Nat) × Fin n).2.val = 2 := by decide +kernel
example : ((⟨3, fun _ => 1⟩ : (n : Nat) ×' (n < 5 → Fin n)).1) = 3 := by decide +kernel
example : (((⟨3, fun _ => 2⟩ : (n : Nat) ×' (n < 5 → Fin n)).2 (by decide)).val) = 2 := by decide +kernel
example : ((⟨5, by decide⟩ : { n : Nat // n % 5 = 0 }).val) = 5 := by decide +kernel
example : (([⟨5, by decide⟩, ⟨10, by decide⟩].map (fun x : { n : Nat // n % 5 = 0 } => x.val)).foldl (· + ·) 0) = 15 := by decide +kernel
example : (3 : Fin 7).val = 3 := by decide +kernel
example : (10 : Fin 7).val = 3 := by decide +kernel
example : ((5 : Fin 7) + 4).val = 2 := by decide +kernel
example : ((5 : Fin 7) * 4).val = 6 := by decide +kernel
example : ((2 : Fin 7) - 4).val = 5 := by decide +kernel
example : (Fin.ofNat 10 (2^65 + 3)).val = 5 := by decide +kernel
example : (-(2 : Fin 7)).val = 5 := by decide +kernel
example : ((3 : Fin 7).succ).val = 4 := by decide +kernel
example : (Fin.last 7).val = 7 := by decide +kernel
example : ((3 : Fin 7).castSucc).val = 3 := by decide +kernel
example : (decide ((3 : Fin 7) = 10)) = true := by decide +kernel
example : (decide ((3 : Fin 7) < 6)) = true := by decide +kernel
example : ((Fin.foldl 5 (fun a i => a * 10 + i.val) 0)) = 1234 := by decide +kernel
example : ((Fin.foldr 5 (fun i a => a * 10 + i.val) 0)) = 43210 := by decide +kernel
example : (List.finRange 5).length = 5 := by decide +kernel
-- Int: representation, division and modulo conventions, literals of both signs.
example : (5 - 9 : Int).natAbs = 4 := by decide +kernel
example : (-5 * 9 : Int).natAbs = 45 := by decide +kernel
example : (-5 * -9 : Int).toNat = 45 := by decide +kernel
example : (3 - 9 : Int).toNat = 0 := by decide +kernel
example : ((-7 : Int) / 2).natAbs = 4 := by decide +kernel
example : ((-7 : Int) % 2).toNat = 1 := by decide +kernel
example : ((-7 : Int) % -2).toNat = 1 := by decide +kernel
example : ((7 : Int) / -2).natAbs = 3 := by decide +kernel
example : (Int.tdiv (-7) 2).natAbs = 3 := by decide +kernel
example : (Int.tmod (-7) 2).natAbs = 1 := by decide +kernel
example : (Int.fdiv (-7) 2).natAbs = 4 := by decide +kernel
example : (Int.fmod 7 (-2)).natAbs = 1 := by decide +kernel
example : ((-7 : Int) / 0).natAbs = 0 := by decide +kernel
example : ((-7 : Int) % 0).natAbs = 7 := by decide +kernel
example : (decide ((-7 : Int) < -6)) = true := by decide +kernel
example : (decide ((-7 : Int) ≤ -8)) = false := by decide +kernel
example : (decide ((2 : Int)^65 - 1 = 36893488147419103231)) = true := by decide +kernel
example : ((-2 : Int)^65 + 1).natAbs = 36893488147419103231 := by decide +kernel
example : (((-1 : Int) >>> 3).natAbs) = 1 := by decide +kernel
example : (((-20 : Int) >>> 2).natAbs) = 5 := by decide +kernel
example : (Int.sign (-4)).natAbs = 1 := by decide +kernel
example : (max (-4 : Int) (-9)).natAbs = 4 := by decide +kernel
example : (Int.negSucc 4).natAbs = 5 := by decide +kernel
example : ((Int.negSucc 4) + 5).toNat = 0 := by decide +kernel
example : (Int.subNatNat 4 9).natAbs = 5 := by decide +kernel
example : (Int.bmod 7 4).natAbs = 1 := by decide +kernel
example : (([-3, 4, -5].foldl (fun a b => a * 3 + b) (0 : Int)).natAbs) = 20 := by decide +kernel
-- BitVec.
example : (5#8 + 255#8).toNat = 4 := by decide +kernel
example : (5#8 - 6#8).toNat = 255 := by decide +kernel
example : (-(1#64)).toNat = 18446744073709551615 := by decide +kernel
example : (200#8 * 3#8).toNat = 88 := by decide +kernel
example : ((0xF0#8 &&& 0x3C#8).toNat) = 48 := by decide +kernel
example : ((0xF0#8 ||| 0x3C#8).toNat) = 252 := by decide +kernel
example : (0xF0#8 ^^^ 0x3C#8).toNat = 204 := by decide +kernel
example : (~~~ 0xF0#8).toNat = 15 := by decide +kernel
example : ((0xF1#8 <<< 1).toNat) = 226 := by decide +kernel
example : ((0xF1#8 >>> 1).toNat) = 120 := by decide +kernel
example : (BitVec.sshiftRight 0xF1#8 1).toNat = 248 := by decide +kernel
example : (0xF1#8).toInt.natAbs = 15 := by decide +kernel
example : (0xF1#8).msb = true := by decide +kernel
example : ((0xF1#8).getLsbD 4) = true := by decide +kernel
example : ((0xF1#8).getLsbD 40) = false := by decide +kernel
example : ((0xA#4) ++ (0x5#4)).toNat = 165 := by decide +kernel
example : ((0xABCD#16).extractLsb 11 4).toNat = 188 := by decide +kernel
example : ((0xAB#8).zeroExtend 16).toNat = 171 := by decide +kernel
example : ((0xAB#8).signExtend 16).toNat = 65451 := by decide +kernel
example : ((0xAB#8).rotateLeft 3).toNat = 93 := by decide +kernel
example : (17#8 / 5#8).toNat = 3 := by decide +kernel
example : (17#8 / 0#8).toNat = 0 := by decide +kernel
example : (17#8 % 5#8).toNat = 2 := by decide +kernel
example : (BitVec.sdiv (-17#8) 5#8).toInt.natAbs = 3 := by decide +kernel
example : (17#8).ult 18#8 = true := by decide +kernel
example : (0xF1#8).slt 1#8 = true := by decide +kernel
example : (decide (0xF1#8 < 1#8)) = false := by decide +kernel
example : (decide (5#8 = 5#8 + 256#8)) = true := by decide +kernel
example : (BitVec.ofNat 128 (2^130 + 2^100)).toNat = 1267650600228229401496703205376 := by decide +kernel
example : ((BitVec.allOnes 200) + 2#200).toNat = 1 := by decide +kernel
example : ((5#0) + 7#0).toNat = 0 := by decide +kernel
-- Fixed width integers.
example : (250 + 10 : UInt8).toNat = 4 := by decide +kernel
example : (3 - 5 : UInt64).toNat = 18446744073709551614 := by decide +kernel
example : (3 - 5 : UInt32).toNat = 4294967294 := by decide +kernel
example : (100 * 100 : UInt8).toNat = 16 := by decide +kernel
example : (((0x80000000 : UInt32) <<< 1).toNat) = 0 := by decide +kernel
example : (((0x80000000 : UInt32) >>> 31).toNat) = 1 := by decide +kernel
example : ((7 : UInt16) / 0).toNat = 0 := by decide +kernel
example : (UInt64.ofNat (2^64 + 5)).toNat = 5 := by decide +kernel
example : ((3000000000 : UInt32).toUInt8).toNat = 0 := by decide +kernel
example : (decide ((200 : UInt8) < 100)) = false := by decide +kernel
-- Char and String.
example : 'a'.toNat = 97 := by decide +kernel
example : (('a' < 'b' : Bool)) = true := by decide +kernel
example : 'Z'.isUpper = true := by decide +kernel
example : 'Z'.toLower.toNat = 122 := by decide +kernel
example : '7'.isDigit = true := by decide +kernel
example : ('7'.toNat - '0'.toNat) = 7 := by decide +kernel
example : (Char.ofNat 0xD800).toNat = 0 := by decide +kernel
example : (Char.ofNat 955).toNat = 955 := by decide +kernel
example : (decide ('x' = 'x')) = true := by decide +kernel
example : (decide ('x' = 'y')) = false := by decide +kernel
example : "hello".length = 5 := by decide +kernel
example : "".length = 0 := by decide +kernel
example : (("abc" == "abc")) = true := by decide +kernel
example : (("abc" == "abd")) = false := by decide +kernel
example : (decide ("abc" = "abcd")) = false := by decide +kernel
example : ("ab" ++ "cd").length = 4 := by decide +kernel
example : (("ab" ++ "cd" == "abcd")) = true := by decide +kernel
example : ("héλ").length = 3 := by decide +kernel
example : ("héλ").utf8ByteSize = 5 := by decide +kernel
example : "abc".toList.length = 3 := by decide +kernel
example : (("a1b22".toList.filter Char.isDigit).foldl (fun a c => a * 10 + (c.toNat - 48)) 0) = 122 := by decide +kernel
example : ((String.ofList ['a', 'b'] == "ab")) = true := by decide +kernel
example : ("abc".toList.map Char.toNat).foldl (· + ·) 0 = 294 := by decide +kernel
-- Array.
example : #[1, 2, 3].size = 3 := by decide +kernel
example : #[4, 5, 6][1] = 5 := by decide +kernel
example : #[4, 5, 6][1]! = 5 := by decide +kernel
example : #[4, 5, 6][7]! = 0 := by decide +kernel
example : #[4, 5, 6].getD 7 9 = 9 := by decide +kernel
example : (#[4, 5, 6].push 7).size = 4 := by decide +kernel
example : code (#[4, 5, 6].push 7).toList = 1004005006007 := by decide +kernel
example : (#[4, 5, 6].foldl (fun a x => a * 10 + x) 0) = 456 := by decide +kernel
example : (#[4, 5, 6].foldr (fun x a => a * 10 + x) 0) = 654 := by decide +kernel
example : code (#[4, 5, 6].map (· * 2)).toList = 1008010012 := by decide +kernel
example : code (#[4, 5, 6].set! 1 9).toList = 1004009006 := by decide +kernel
example : code (#[4, 5, 6].reverse).toList = 1006005004 := by decide +kernel
example : code (#[4, 5, 6] ++ #[7]).toList = 1004005006007 := by decide +kernel
example : (#[4, 5, 6].contains 5) = true := by decide +kernel
example : ((#[4, 5] == #[4, 5])) = true := by decide +kernel
example : (decide (#[4, 5] = #[4, 6])) = false := by decide +kernel
example : code (Array.range 4).toList = 1000001002003 := by decide +kernel
example : (Array.replicate 3 7)[2]! = 7 := by decide +kernel
example : (#[4, 5, 6].pop).size = 2 := by decide +kernel
example : #[4, 5, 6].back! = 6 := by decide +kernel
example : (3, true, 5).2.2 = 5 := rfl
example : (3 : Fin 7).val = 3 := rfl
example : (5#8 + 255#8).toNat = 4 := rfl
example : (5 - 9 : Int).natAbs = 4 := rfl
example : (decide ((3 : Fin 7) = 10)) = true := by decide
example : (some 4).getD 5 = 4 := by decide
example : 'a'.toNat = 97 := by decide
