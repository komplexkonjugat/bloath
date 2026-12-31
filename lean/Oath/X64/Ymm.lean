import Oath.X64.State

namespace Oath.X64
set_option backward.match.sparseCases false

abbrev Half := Fin (2^128)

def half (x : Nat) : Half := ⟨x%2^128,Nat.mod_lt _ (by decide)⟩

structure Ymm where
  low : Half
  high : Half

namespace Ymm

def zero : Ymm := ⟨half 0,half 0⟩
def bits (r : Ymm) := r.low.val + 2^128*r.high.val

def write (old : Ymm) (vex : Bool) (width x : Nat) : Ymm :=
  ⟨half x,if width == 256 then half (x/2^128) else if vex then half 0 else old.high⟩

theorem vex_upper (r : Ymm) (x : Nat) : (r.write true 128 x).high.val = 0 := rfl

theorem legacy_upper (r : Ymm) (x : Nat) : (r.write false 128 x).high = r.high := rfl

theorem low_write (r : Ymm) (vex : Bool) (w x : Nat) :
    (r.write vex w x).bits%2^128 = x%2^128 := by
  rw [bits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (r.write vex w x).low.isLt]
  rfl

-- Merge exactly one scalar result into the low XMM half. The source
-- of the retained lanes is independent of the destination under VEX.
def merge (w keep x : Nat) := x%2^w + 2^w*(keep%2^128/2^w)

theorem scalar_parts (r : Ymm) (vex : Bool) (keep x : Nat) (size : w = 32 ∨ w = 64) :
    let z := (r.write vex 128 (merge w keep x)).low.val
    z%2^w = x%2^w ∧ z/2^w = keep%2^128/2^w := by
  have pos : 0 < 2^w := Nat.pow_pos (by decide)
  have div : merge w keep x / 2^w = keep%2^128/2^w := by
    rw [merge,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt x pos),Nat.zero_add]
  have factor : 2^(128-w)*2^w = 2^128 := by rcases size with rfl | rfl <;> decide
  have small : merge w keep x < 2^128 := by
    rw [← factor,← Nat.div_lt_iff_lt_mul pos,div,Nat.div_lt_iff_lt_mul pos,factor]
    exact Nat.mod_lt _ (by decide)
  change merge w keep x%2^128%2^w = _ ∧ merge w keep x%2^128/2^w = _
  rw [Nat.mod_eq_of_lt small,div,merge,Nat.add_mul_mod_self_left,Nat.mod_mod]
  exact ⟨rfl,rfl⟩

end Ymm

namespace ByteMap

-- Compose the existing permission checks for unaligned 16/32-byte
-- operands. No intermediate map escapes if any chunk is refused.
def loadChunks (m : ByteMap) (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do return (← m.load a 8) + 2^64*(← m.loadChunks (a+8) n)

def storeChunks (m : ByteMap) (a v : Nat) : Nat → Option ByteMap
  | 0 => some m
  | n+1 => do (← m.store a 8 v).storeChunks (a+8) (v/2^64) n

theorem chunks_code {m : ByteMap} (ok : m.storeChunks a v n = some out)
    (hit : m.cell p = some c) (x : c.x = true) : out.cell p = some c := by
  induction n generalizing m a v with
  | zero => cases ok; exact hit
  | succ n ih =>
    obtain ⟨_,first,last⟩ := Option.bind_eq_some_iff.mp ok
    exact ih last (store_code first hit x)

end ByteMap

namespace MXCSR

-- RNE, all six exceptions masked, DAZ=FTZ=0, no reserved high bits.
-- Status bits 0..5 are sticky and do not affect admission.
def valid (csr : Nat) := csr/64 == 0x7e

def raise (csr exceptions : Nat) :=
  Word.bits (· || ·) 6 csr exceptions + 64*(csr/64)

theorem controls (csr exceptions : Nat) : valid (raise csr exceptions) = valid csr := by
  have small (k a b : Nat) : Word.bits (· || ·) k a b < 2^k := by
    induction k generalizing a b with
    | zero => exact Nat.zero_lt_one
    | succ k ih =>
      have bit (x : Bool) : x.toNat < 2 := by cases x <;> decide
      rw [Word.bits,Nat.pow_succ,← Nat.div_lt_iff_lt_mul (by decide : 0 < 2),
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (bit _),Nat.zero_add]
      exact ih ..
  unfold valid raise
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (small 6 csr exceptions),Nat.zero_add]

end MXCSR

/-- The combined machine embeds the integer state and adds the 16
    architectural YMM registers with their overlapping XMM views. -/
structure Machine where
  core : State
  vec : GP → Ymm := fun _ => .zero
  mxcsr : Nat := 0x1f80

namespace Machine

def put (s : Machine) (i : GP) (vex : Bool) (w v : Nat) : Machine :=
  {s with vec := fun j => if i = j then (s.vec i).write vex w v else s.vec j}

theorem put_same (s : Machine) (i : GP) (vex : Bool) (w v : Nat) :
    (s.put i vex w v).vec i = (s.vec i).write vex w v := ite_eq_left rfl

theorem put_other (s : Machine) (ne : i ≠ j) :
    (s.put i vex w v).vec j = s.vec j := ite_eq_right ne

def raise (s : Machine) (flags : Nat) := {s with mxcsr := MXCSR.raise s.mxcsr flags}

def clear (s : Machine) (all : Bool) : Machine :=
  {s with vec := fun i => if all then .zero else ⟨(s.vec i).low,half 0⟩}

def read (s : Machine) (a : Operand) (aligned := false) : Effect Nat := do
  match a with
  | .vec n w => return (s.vec (← State.index n)).bits%2^w
  | .mem addr w =>
    if w ≤ 64 then return ← s.core.read a
    let p ← s.core.address addr
    if aligned && p%(w/8) != 0 then throw .address
    need .read (s.core.mem.loadChunks p (w/64))
  | _ => s.core.read a

def write (s : Machine) (vex : Bool) (d : Operand) (v : Nat) (aligned := false) : Effect Machine := do
  match d with
  | .vec n w => return s.put (← State.index n) vex w v
  | .mem addr w =>
    if w ≤ 64 then return {s with core := ← s.core.write d v}
    let p ← s.core.address addr
    if aligned && p%(w/8) != 0 then throw .address
    let mem ← need .write (s.core.mem.storeChunks p v (w/64))
    return {s with core := {s.core with mem}}
  | _ => return {s with core := ← s.core.write d v}

end Machine
end Oath.X64
