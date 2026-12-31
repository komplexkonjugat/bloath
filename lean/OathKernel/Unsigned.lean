import OathKernel.CutReadback
import OathKernel.Imports

namespace OathKernel.Structured
open Synth
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

def mux (b l r out : Bool) : Plan :=
  .test ⟨false,b,l.toNat,r.toNat,out.toNat⟩

theorem select {b l r out : Bool} (h : (mux b l r out).valid) :
    (if b then r else l) = out := by
  apply Bool.eq_iff_iff.mpr
  rw [← Bool.toNat_eq_one,← Bool.toNat_eq_one (b := out)]
  cases b <;> exact iff_of_eq (congrArg (· = 1) h)

def square (f : Bool → Bool → Plan) : Plan :=
  .both (.both (f false false) (f false true)) (.both (f true false) (f true true))

theorem corner {f : Bool → Bool → Plan} (h : (square f).valid) (x y : Bool) :
    (f x y).valid := by
  cases x <;> cases y
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

def xorCell (x y : Bool) := mux x y (!y) (x != y)
def lanes := square xorCell
def xorBit (a b : Bool) := if a then !b else b

theorem xor_bit (h : lanes.valid) (a b : Bool) : xorBit a b = (a != b) :=
  select (corner (f := xorCell) h a b)

def bor (w x y : Nat) := bits w fun i => digit x i || digit y i
def bxor (w x y : Nat) := bits w fun i => xorBit (digit x i) (digit y i)
def bnot (w x : Nat) := bits w fun i => xorBit (digit x i) true

theorem repack {w x : Nat} (h : x < 2^w) : bits w (digit x) = x := by
  apply small_digits (bits_lt ..) h
  intro i hi
  rw [digit_bits _ _ _ hi]

theorem or_zero {w x y : Nat} (a : x < 2^w) (b : y < 2^w) :
    bor w x y = 0 ↔ x = 0 ∧ y = 0 := by
  have zero (i : Nat) : digit 0 i = false := by simp [digit]
  constructor
  · intro eq
    have off (i : Nat) (hi : i < w) : digit x i = false ∧ digit y i = false := by
      apply Bool.or_eq_false_iff.mp
      rw [← digit_bits w i (fun j => digit x j || digit y j) hi,← bor,eq,zero]
    have pos : 0 < 2^w := Nat.pow_pos (by decide)
    exact ⟨small_digits a pos (fun i p => by rw [(off i p).1,zero]),
      small_digits b pos (fun i p => by rw [(off i p).2,zero])⟩
  · rintro ⟨rfl,rfl⟩
    apply small_digits (bits_lt ..) (Nat.pow_pos (by decide))
    intro i hi
    rw [digit_bits _ _ _ hi,zero]
    exact Iff.rfl

inductive BitOp where | bitXor | bitNot | shlWrap | shrWrap | shlChecked | shrChecked

def supported (w : Nat) := decide (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)

-- A shift only changes wiring. A missing source supplies a zero lane.
def source (left : Bool) (w count i : Nat) : Option Nat :=
  if i < w then
    if left then
      if count % w ≤ i then some (i - count % w) else none
    else if i + count % w < w then some (i + count % w) else none
  else none

def route (left : Bool) (w count : Nat) (f : Nat → Bool) (i : Nat) :=
  (source left w count i).any f

def shift (left : Bool) (w x count : Nat) := bits w (route left w count (digit x))

def unsigned (op : BitOp) (w x rhs y : Nat) : Option Nat :=
  if supported w && supported rhs && decide (x < 2^w ∧ y < 2^rhs) then
    match op with
    | .bitXor => if w = rhs then some (bxor w x y) else none
    | .bitNot => if w = rhs ∧ y = 0 then some (bnot w x) else none
    | .shlWrap => some (shift true w x y)
    | .shrWrap => some (shift false w x y)
    | .shlChecked => if y < w then some (shift true w x y) else none
    | .shrChecked => if y < w then some (shift false w x y) else none
  else none

theorem source_in_range {left : Bool} {w c i j : Nat} (ok : source left w c i = some j) :
    i < w ∧ j < w := by
  unfold source at ok
  split at ok
  next bound =>
    refine ⟨bound,?_⟩
    split at ok
    · split at ok
      · cases ok; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) bound
      contradiction
    split at ok
    · cases ok; assumption
    contradiction
  contradiction

theorem low_bit (x : Nat) : (digit x 0).toNat = x % 2 := by
  rw [digit,Nat.pow_zero,Nat.div_one]
  rcases Nat.mod_two_eq_zero_or_one x with eq|eq <;> rw [eq] <;> rfl

-- Low k bits are the residue modulo 2^k. Reconstruct the quotient
-- explicitly so the argument also works at k = 0.
theorem truncate (k x : Nat) : bits k (digit x) = x % 2^k := by
  induction k generalizing x with
  | zero => exact (Nat.mod_one x).symm
  | succ k ih =>
    have step : (fun i => digit x (i+1)) = digit (x/2) := by
      funext i
      rw [digit,digit,Nat.pow_succ,Nat.mul_comm (2^i),Nat.div_div_eq_div_mul]
    rw [bits,step,low_bit,ih,Nat.pow_succ,Nat.mul_comm (2^k)]
    symm
    apply ((Nat.div_mod_unique (d := x/2/2^k) (Nat.mul_pos (by decide : 0 < 2)
      (Nat.pow_pos (by decide : 0 < 2)))).mpr ?_).2
    constructor
    · rw [Nat.mul_assoc,Nat.add_assoc,← Nat.left_distrib,Nat.mod_add_div,Nat.mod_add_div]
    · apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 2 (Nat.mod_lt (x/2)
        (Nat.pow_pos (by decide : 0 < 2))))
      rw [Nat.mul_succ,Nat.add_comm]
      exact Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2)) _

def countMask (w count : Nat) := bits 64 fun i => digit count i && digit (w-1) i

theorem mask_count {w : Nat} (ok : supported w) (count : Nat) :
    countMask w count = count % w := by
  have mask (k : Nat) (a : ∀ i, i < 64 → digit (w-1) i = decide (i < k))
      (eq : w = 2^k) : countMask w count = count % w := by
    have lt : k ≤ 64 := by
      have h := of_decide_eq_true ok
      have cap : w ≤ 64 := by rcases h with rfl|rfl|rfl|rfl <;> decide
      have le : k < 2^k := Nat.lt_two_pow_self
      rw [← eq] at le
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le le cap)
    rw [eq,← truncate]
    apply small_digits (bits_lt ..) (Nat.lt_of_lt_of_le (bits_lt ..)
      (Nat.pow_le_pow_right (by decide) lt))
    intro i bound
    rw [← eq,digit_bits _ _ _ bound,a i bound]
    by_cases inside : i < k
    · rw [decide_eq_true inside,digit_bits _ _ _ inside,Bool.and_true]
    have small := Nat.lt_of_lt_of_le (bits_lt k (digit count))
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside))
    rw [decide_eq_false inside,Bool.and_false,digit,Nat.div_eq_of_lt small]
    exact Iff.rfl
  have all (v k : Nat) (h : (List.range 64).all
      (fun i => decide (digit (v-1) i = decide (i < k)))) (i : Nat) (hi : i < 64) :
      digit (v-1) i = decide (i < k) :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rcases of_decide_eq_true ok with rfl|rfl|rfl|rfl
  · exact mask 3 (all 8 3 (by decide)) rfl
  · exact mask 4 (all 16 4 (by decide)) rfl
  · exact mask 5 (all 32 5 (by decide)) rfl
  · exact mask 6 (all 64 6 (by decide)) rfl

theorem bitwise (h : lanes.valid) (w x y count : Nat) (left : Bool) :
    bxor w x y = bits w (fun i => digit x i != digit y i) ∧
    bnot w x = bits w (fun i => !digit x i) ∧
    shift left w (bxor w x y) count = bxor w (shift left w x count) (shift left w y count) ∧
    shift left w x count < 2^w := by
  refine ⟨congrArg (bits w) (funext fun _ => xor_bit h ..),?_,?_,bits_lt ..⟩
  · apply congrArg (bits w)
    funext i
    rw [xor_bit h]
    cases digit x i <;> rfl
  apply small_digits (bits_lt ..) (bits_lt ..)
  intro i lt
  simp only [shift,bxor,digit_bits _ _ _ lt,route]
  cases e : source left w count i with
  | none => exact Iff.rfl
  | some j =>
    simp only [Option.any_some,digit_bits _ _ _ (source_in_range e).2]

theorem typed_logic (h : lanes.valid) {w x y : Nat} (width : supported w)
    (a : x < 2^w) (b : y < 2^w) :
    unsigned .bitXor w x w y = some (bits w fun i => digit x i != digit y i) ∧
    unsigned .bitNot w x w 0 = some (bits w fun i => !digit x i) := by
  have law := bitwise h w x y 0 false
  have zero : 0 < 2^w := Nat.pow_pos (by decide)
  simp only [unsigned,width,a,b,zero,and_self,decide_true,Bool.and_self,ite_true,law.1,law.2.1]

theorem typed_shift {w rhs x count : Nat} (width : supported w) (countType : supported rhs)
    (value : x < 2^w) (fit : count < 2^rhs) :
    unsigned .shlWrap w x rhs count = some (shift true w x count) ∧
    unsigned .shrWrap w x rhs count = some (shift false w x count) ∧
    unsigned .shlChecked w x rhs count = (if count < w then some (shift true w x count) else none) ∧
    unsigned .shrChecked w x rhs count = (if count < w then some (shift false w x count) else none) ∧
    countMask w count = count % w := by
  simp only [unsigned,width,countType,value,fit,and_self,decide_true,Bool.and_self,ite_true,mask_count width]

def lower (x : Nat) := if 65 ≤ x ∧ x ≤ 90 then x+32 else x
def letter (x : Nat) := 97 ≤ bor 8 x 32 ∧ bor 8 x 32 ≤ 122
instance (x : Nat) : Decidable (letter x) := by unfold letter; infer_instance
def folded (x y : Nat) := x = y ∨ letter x ∧ bxor 8 x y = 32

theorem flip_bit (h : lanes.valid) {x y : Nat} (fit : y < 256) :
    bxor 8 x y = 32 ↔ bxor 8 x 32 = y := by
  have swap (a b c : Bool) : xorBit a b = c ↔ xorBit a c = b := by
    rw [xor_bit h,xor_bit h]
    cases a <;> cases b <;> cases c <;> decide
  have eq (a b : Nat) (lt : b < 256) :
      bxor 8 x a = b ↔ ∀ i, i < 8 → xorBit (digit x i) (digit a i) = digit b i := by
    constructor
    · intro same i bound
      rw [← same,bxor,digit_bits _ _ _ bound]
    intro all
    apply small_digits (bits_lt ..) lt
    intro i bound
    rw [digit_bits _ _ _ bound,all i bound]
  rw [eq y 32 (by decide),eq 32 y fit]
  exact ⟨fun p i hi => (swap ..).mp (p i hi),fun p i hi => (swap ..).mpr (p i hi)⟩

-- Only 256 single-byte cases are needed. The second operand is recovered
-- by cancellation of the already checked XOR operation.
def alphabet (x : Nat) :=
  (letter x → lower (bxor 8 x 32) = lower x) ∧
  (65 ≤ x ∧ x ≤ 90 → letter x ∧ bxor 8 x 32 = x+32 ∧ letter (x+32) ∧ bxor 8 (x+32) 32 = x)
instance (x : Nat) : Decidable (alphabet x) := by unfold alphabet; infer_instance

set_option maxHeartbeats 8000000 in
theorem ascii (h : lanes.valid) {x y : Nat} (a : x < 256) (b : y < 256) :
    lower x = lower y ↔ folded x y := by
  have all : (List.range 256).all (fun n => decide (alphabet n)) := by decide +kernel
  have row {n : Nat} (p : n < 256) : alphabet n :=
    of_decide_eq_true (List.all_eq_true.mp all n (List.mem_range.mpr p))
  rw [folded,flip_bit h b]
  constructor
  · unfold lower
    intro eq
    split at eq
    next up =>
      split at eq
      · exact Or.inl (Nat.add_right_cancel eq)
      have info := (row a).2 up
      exact Or.inr ⟨info.1,info.2.1.trans eq⟩
    split at eq
    next up =>
      rw [eq]
      exact Or.inr ((row b).2 up).2.2
    exact Or.inl eq
  rintro (rfl|⟨ok,rfl⟩)
  · rfl
  exact ((row a).1 ok).symm

def masked (x : Nat) := bits 64 (fun i => digit x i && digit 16 i)

theorem flag (x : Nat) :
    shift false 64 x 4 % 2 = masked x / 16 ∧ shift false 64 x 4 % 2 = x / 16 % 2 := by
  have eq : masked x = bits 64 (fun i => decide (i = 4) && digit x 4) := by
    have table : (List.range 64).all (fun i => decide (digit 16 i = decide (i = 4))) := by decide
    apply small_digits (bits_lt ..) (bits_lt ..)
    intro i lt
    rw [digit_bits _ _ _ lt,digit_bits _ _ _ lt,
      of_decide_eq_true (List.all_eq_true.mp table i (List.mem_range.mpr lt))]
    by_cases same : i = 4
    · rw [same,Bool.and_comm]
    rw [decide_eq_false same,Bool.and_false,Bool.false_and]
  have bit : (digit x 4).toNat = x / 16 % 2 := by
    change (decide (x / 16 % 2 = 1)).toNat = _
    rcases Nat.mod_two_eq_zero_or_one (x/16) with e|e <;> rw [e] <;> rfl
  rw [← low_bit,shift,digit_bits _ _ _ (by decide : 0 < 64),eq,← bit]
  change (digit x 4).toNat = _ ∧ (digit x 4).toNat = _
  cases digit x 4 <;> decide

end OathKernel.Structured
