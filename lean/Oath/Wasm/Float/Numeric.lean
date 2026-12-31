import Oath.Wasm.Float.Publish

/- Shared scalar and per-lane lowering. In particular there is no
   operand-dependent rewrite on the four arithmetic instructions. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Produced)
open Linear (Seq raw_bits flag_bits)
open Heap (Atom Known)
set_option backward.match.sparseCases false

def arithOp (f : FP) (k : Nat) := (if f = .f32 then 0x92 else 0xa0) + (k-16)
def cmpOp (f : FP) (k : Nat) :=
  (if f = .f32 then 0x5b else 0x61) + (if k = 24 then 4 else if k = 25 then 3 else k-21)
def mathOp (f : FP) (k : Nat) :=
  (if f = .f32 then 0x8b else 0x99) + match k with
    | 0 => 6 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4
def negOp (f : FP) := if f = .f32 then 0x8c else 0x9a
def arith (f : FP) (tag : Nat) : Seq :=
  [(.numeric (arithOp f tag),[floatType f,floatType f])]
def binary (f : FP) (k : Nat) (x y : Atom) :=
  let args := read f x ++ read f y [floatType f]
  if 21 ≤ k then args ++ [(.numeric (cmpOp f k),[floatType f,floatType f])] ++ extend
  else args ++ arith f k ++ pack f
def monadic (f : FP) (k : Nat) (x : Atom) :=
  read f x ++ [(.numeric k,[floatType f])] ++ pack f
def convert (f g : FP) (x : Atom) :=
  read f x ++ [(.numeric (if f = .f32 then 0xbb else 0xb6),[floatType f])] ++ pack g
def select (cond x y : Atom) :=
  x.read ++ y.read [.i64] ++ cond.read [.i64,.i64] ++ wrap [.i64,.i64] ++
    [(.select none,[.i32,.i64,.i64])]

variable {c : Site} {ls : Locals} {a b k n bit : Nat} {f g : FP} {x y mask : Atom} {s : Seq}

theorem exact_word (e : Exact c ls [] s ls [raw a]) : Outputs c ls s none (Eq a) :=
  Outputs.exact <| (e.only (z := a)).map (fun i h => ⟨i,h,rfl,by cases h; rfl⟩)
    (fun j h => ⟨j,h,rfl,by cases h; rfl⟩)

theorem arithmetic_op (f : FP) (a b : Nat) (h : 16 ≤ k ∧ k ≤ 19) :
    Numeric.effect (arithOp f k) = some (Numeric.binary (floatType f) (floatType f)) ∧
    Numeric.two (arithOp f k) a b = .arithmetic f (f.binary k a b) := by
  have : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by
    rcases Nat.eq_or_lt_of_le h.1 with eq|lt
    · exact .inl eq.symm
    rcases Nat.eq_or_lt_of_le lt with eq|lt
    · exact .inr (.inl eq.symm)
    rcases Nat.eq_or_lt_of_le lt with eq|lt
    · exact .inr (.inr (.inl eq.symm))
    exact .inr (.inr (.inr (Nat.le_antisymm h.2 lt)))
  rcases this with rfl|rfl|rfl|rfl <;> cases f <;> exact ⟨rfl,rfl⟩

theorem comparison_op (f : FP) (a b : Nat) (h : 21 ≤ k ∧ k ≤ 26) :
    Numeric.effect (cmpOp f k) = some (Numeric.binary (floatType f) .i32) ∧
    Numeric.two (cmpOp f k) a b = .exact (f.binary k a b) := by
  have : k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 := by
    have lt := h.1
    repeat' (rcases Nat.eq_or_lt_of_le lt with eq|lt; exact .inl eq.symm; apply Or.inr)
    exact Nat.le_antisymm h.2 lt
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> cases f <;> exact ⟨rfl,rfl⟩

theorem math_op (f : FP) (a : Nat) (h : k < 5) (ne : k ≠ 1) :
    Numeric.effect (mathOp f k) = some (Numeric.unary (floatType f) (floatType f)) ∧
    Numeric.one (mathOp f k) a = .arithmetic f (f.math k a) := by
  have : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with eq|lt
    · exact .inl eq.symm
    have lt := Nat.lt_of_le_of_ne lt (Ne.symm ne)
    rcases Nat.eq_or_lt_of_le lt with eq|lt
    · exact .inr (.inl eq.symm)
    rcases Nat.eq_or_lt_of_le lt with eq|lt
    · exact .inr (.inr (.inl eq.symm))
    exact .inr (.inr (.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) lt)))
  rcases this with rfl|rfl|rfl|rfl <;> cases f <;> exact ⟨rfl,rfl⟩

theorem calculate (ha : a < 2^f.width) (hb : b < 2^f.width) (h : 16 ≤ k ∧ k ≤ 19) :
    Runs c ls [bits f b,bits f a] (arith f k) (ResultLane f (canonicalPair f a b) (f.binary k a b))
      (fun _ => ls) (fun v => [bits f v]) := by
  obtain ⟨eff,op⟩ := arithmetic_op f a b h
  have eq : Numeric.two (arithOp f k) (bits f a).bits (bits f b).bits =
      .arithmetic f (f.binary k a b) := by rw [bit_value ha,bit_value hb]; exact op
  have go := arithmetic2 (c := c) (ls := ls) (xs := []) eff eq (f.binary_lt ..)
  rw [bit_value ha,bit_value hb] at go
  exact go

theorem comparison (ha : a < 2^f.width) (hb : b < 2^f.width) (h : 21 ≤ k ∧ k ≤ 26) :
    Exact c ls [bits f b,bits f a] [(.numeric (cmpOp f k),[floatType f,floatType f])]
      ls [flag (f.binary k a b)] := by
  obtain ⟨eff,op⟩ := comparison_op f a b h
  apply Exact.pure
  intro rest
  let cur := cursor c ls rest [bits f b,bits f a]
  change cur.perform (.numeric (cmpOp f k)) = _
  delta Cursor.perform effect
  dsimp only
  rw [eff]
  suffices cur.calculate (Numeric.binary (floatType f) .i32) []
      (Numeric.two (cmpOp f k) (bits f a).bits (bits f b).bits) =
      some (.tick (c.atOps ls [] rest [flag (f.binary k a b)])) by cases f <;> exact this
  rw [bit_value ha,bit_value hb,op]; cases f <;> rfl

theorem arithmetic (left : Known c ls n x a) (right : Known c ls n y b)
    (ha : a < 2^f.width) (hb : b < 2^f.width) (h : 16 ≤ k ∧ k ≤ 19) :
    Outputs c ls (binary f k x y) (some f) (Produced f (f.binary k a b)) := by
  rw [binary,ite_eq_right (Nat.not_le.mpr (Nat.lt_of_le_of_lt h.2 (by decide : 19 < 21)))]
  exact Outputs.arithmetic ((((read_float left ha).seq (read_float right hb)).pre
    (calculate ha hb h)).post (fun _ choice => .pack (chosen (f.binary_lt ..) choice.produced)))
      (f.binary_lt ..) (.inl rfl) (fun _ choice => choice.produced)

theorem compare (left : Known c ls n x a) (right : Known c ls n y b)
    (ha : a < 2^f.width) (hb : b < 2^f.width) (h : 21 ≤ k ∧ k ≤ 26) :
    Exact c ls [] (binary f k x y) ls [raw (f.binary k a b)] := by
  rw [binary,ite_eq_left h.1]
  exact (((read_float left ha).seq (read_float right hb)).seq (comparison ha hb h)).seq
    (.extend (Nat.lt_trans (f.comparison_lt a b h.1) (by decide)))

theorem neg (v : Known c ls n x a) (small : a < 2^f.width) :
    Exact c ls [] (monadic f (negOp f) x) ls [raw (f.negate a)] := by
  have op : Numeric.effect (negOp f) = some (Numeric.unary (floatType f) (floatType f)) := by
    cases f <;> rfl
  have eq : Numeric.one (negOp f) (bits f a).bits = .exact (f.negate a) := by
    rw [bit_value small]; cases f <;> rfl
  exact ((read_float v small).seq (unary op eq)).seq (.pack (f.negate_lt _))

theorem abs (v : Known c ls n x a) (small : a < 2^f.width) :
    Exact c ls [] (monadic f (mathOp f 1) x) ls [raw (f.math 1 a)] := by
  have op : Numeric.effect (mathOp f 1) = some (Numeric.unary (floatType f) (floatType f)) := by
    cases f <;> rfl
  have eq : Numeric.one (mathOp f 1) (bits f a).bits = .exact (f.math 1 a) := by
    rw [bit_value small]; cases f <;> rfl
  exact ((read_float v small).seq (unary op eq)).seq (.pack (f.math_lt ..))

theorem math (v : Known c ls n x a) (small : a < 2^f.width) (h : k < 5) (ne : k ≠ 1) :
    Outputs c ls (monadic f (mathOp f k) x) (some f) (Produced f (f.math k a)) := by
  obtain ⟨eff,op⟩ := math_op f a h ne
  have eq : Numeric.one (mathOp f k) (bits f a).bits = .arithmetic f (f.math k a) := by
    rw [bit_value small]; exact op
  exact Outputs.arithmetic (((read_float v small).pre (arithmetic1 eff eq (f.math_lt ..))).post
    (fun _ choice => .pack (chosen (f.math_lt ..) choice.produced)))
      (f.math_lt ..) (.inl rfl) (fun _ choice => choice.produced)

theorem conversion (v : Known c ls n x a) (small : a < 2^f.width) (ne : f ≠ g) :
    Outputs c ls (convert f g x) (some g) (Produced g (f.convert g a)) := by
  let op := if f = .f32 then 0xbb else 0xb6
  have eff : Numeric.effect op = some (Numeric.unary (floatType f) (floatType g)) := by
    cases f <;> cases g <;> first | contradiction | rfl
  have eq : Numeric.one op (bits f a).bits = .arithmetic g (f.convert g a) := by
    rw [bit_value small]; cases f <;> cases g <;> first | contradiction | rfl
  exact Outputs.arithmetic (((read_float v small).pre (arithmetic1 eff eq (f.convert_lt ..))).post
    (fun _ choice => .pack (chosen (f.convert_lt ..) choice.produced)))
      (f.convert_lt ..) (.inl rfl) (fun _ choice => choice.produced)

theorem select_bits (m : Known c ls n mask bit) (left : Known c ls n x a)
    (right : Known c ls n y b) (small : bit < 2) :
    Exact c ls [] (select mask x y) ls [raw (if bit = 1 then a else b)] := by
  refine ((((load left).seq (load right)).seq (load m)).seq (.wrap m.1)).seq (.pure ?_)
  intro rest
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ small) with rfl|rfl <;> rfl

end Oath.Wasm.Structural.Float
