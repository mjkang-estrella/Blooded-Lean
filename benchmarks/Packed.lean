-- Repeatedly read unaligned fields from a shared Nat. Ordinary Nat.rec,
-- including a 65-bit addend that takes the accumulator out of scalar range.
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def packed : Nat := (2^(20*8192) - 1) / (2^20-1) * 320001

def readField (x i : Nat) := Nat.land (Nat.shiftRight x (20*i)) 1048575

def sumFields (n : Nat) := Nat.rec (motive := fun _ => Nat) 0
  (fun i s => bif Nat.ble i 7000 then s + (readField packed i + 2^64) else s) n

example : sumFields 8192 = 7001 * (320001 + 2^64) := by decide +kernel
