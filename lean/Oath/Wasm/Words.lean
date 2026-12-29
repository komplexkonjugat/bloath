import Oath.Wasm.Invoke

/- A value judgement for expressions. The bound is needed even on the
   unselected side of select: both subexpressions execute. -/
namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Integer Values bits)
set_option backward.match.sparseCases false

def wide : Integer := ⟨64,true⟩

structure Size (t : Integer) : Prop where
  pos : 0 < t.bits
  le : t.bits ≤ 64

structure Eval (v : Values) (x : Expr) (a : Nat) : Prop where
  eq : x.eval v = some a
  lt : a < 2^64

variable {v : Values} {x y z : Expr} {a b k n : Nat} {t : Integer} {u : Int}

theorem size_iff : width t.bits = true ↔ Size t := by
  simp only [width,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.pos,h.le⟩⟩

theorem Size.cap (w : Size t) (h : a < t.modulus) : a < 2^64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) w.le)

theorem Size.half (w : Size t) : t.modulus/2 < 2^64 :=
  w.cap ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    (by rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)))

theorem Size.last (w : Size t) : t.modulus-1 < 2^64 :=
  w.cap (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)

theorem Size.count (w : Size t) : t.bits < 2^64 := Nat.lt_of_le_of_lt w.le (by decide)

theorem Size.encode (w : Size t) (u : Int) : t.encode u < 2^64 := w.cap (t.encode_range _)

theorem narrow_limit (lt : t.bits < 64) : t.modulus < 2^64 := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
  rw [Nat.pow_succ,Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem nested_mod (w : Size t) (u : Int) : wide.encode u % t.modulus = t.encode u := by
  have dvd : (t.modulus : Int) ∣ (wide.modulus : Int) := by
    obtain ⟨k,eq⟩ := Nat.pow_dvd_pow 2 w.le
    exact ⟨k,by rw [← Int.natCast_mul]; exact congrArg Nat.cast eq⟩
  unfold Integer.encode
  rw [← Int.emod_emod_of_dvd _ dvd,
    ← Int.toNat_of_nonneg (Int.emod_nonneg u (Int.ne_of_gt wide.positive)),
    ← Int.natCast_emod,Int.toNat_natCast]
  rfl

namespace Eval

theorem lit (h : a < 2^64) : Eval v (.lit a) a :=
  ⟨ite_eq_left h,h⟩

theorem zero : Eval v (.lit 0) 0 := lit (by decide)
theorem one : Eval v (.lit 1) 1 := lit (by decide)

theorem choose {c : Bool} (cond : Eval v z c.toNat) (hx : Eval v x a) (hy : Eval v y b) :
    Eval v (.choose z x y) (if c then a else b) := by
  constructor
  · simp only [Expr.eval,hx.eq,hy.eq,cond.eq,bind,Option.bind]
    cases c <;> rfl
  · split <;> first | exact hx.lt | exact hy.lt

theorem bin {r : Val} (hx : Eval v x a) (hy : Eval v y b)
    (ty : Numeric.effect k = some (Numeric.binary .i64 r))
    (out : (if k ≤ 0x5a then Val.i32 else Val.i64) = r)
    (result : Numeric.two k a b = .exact n) :
    (Expr.bin k x y).eval v = some (n % 2^r.width) := by
  simp only [Expr.eval,hx.eq,hy.eq,bind,Option.bind]
  unfold compute
  rw [show (raw a).bits = a from Nat.mod_eq_of_lt hx.lt,
    show (raw b).bits = b from Nat.mod_eq_of_lt hy.lt,ty,out,result]
  cases r <;> rfl

theorem op (k : Nat) (hx : Eval v x a) (hy : Eval v y b)
    (ty : Numeric.effect k = some (Numeric.binary .i64 .i64))
    (out : (if k ≤ 0x5a then Val.i32 else Val.i64) = .i64)
    (result : Numeric.two k a b = .exact n) :
    Eval v (.bin k x y) (n % 2^64) :=
  ⟨hx.bin hy ty out result,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem exactOp (k : Nat) (hx : Eval v x a) (hy : Eval v y b)
    (ty : Numeric.effect k = some (Numeric.binary .i64 .i64))
    (out : (if k ≤ 0x5a then Val.i32 else Val.i64) = .i64)
    (result : Numeric.two k a b = .exact n) (lt : n < 2^64) :
    Eval v (.bin k x y) n := by
  have h := hx.op k hy ty out result
  rwa [Nat.mod_eq_of_lt lt] at h

theorem cmp (k : Nat) (hx : Eval v x a) (hy : Eval v y b)
    (ty : Numeric.effect k = some (Numeric.binary .i64 .i32))
    (out : (if k ≤ 0x5a then Val.i32 else Val.i64) = .i32) (c : Bool)
    (result : Numeric.two k a b = .exact c.toNat) : Eval v (.bin k x y) c.toNat := by
  have h := hx.bin hy ty out result
  cases c <;> exact ⟨h,by decide⟩

theorem equal (hx : Eval v x a) (hy : Eval v y b) :
    Eval v (.bin 0x51 x y) (decide (a = b)).toNat := by
  have eq : (a == b) = decide (a = b) := by rw [Bool.eq_iff_iff,Nat.beq_eq_true_eq,decide_eq_true_eq]
  rw [← eq]; exact hx.cmp _ hy rfl rfl _ rfl

theorem diff (hx : Eval v x a) (hy : Eval v y b) :
    Eval v (.bin 0x52 x y) (decide (a ≠ b)).toNat := by
  have eq : (a != b) = decide (a ≠ b) := by rw [Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq]
  rw [← eq]; exact hx.cmp _ hy rfl rfl _ rfl

theorem ge (hx : Eval v x a) (hy : Eval v y b) :
    Eval v (.bin 0x5a x y) (decide (a ≥ b)).toNat := hx.cmp _ hy rfl rfl _ rfl

theorem less (hx : Eval v x a) (hy : Eval v y b) :
    Eval v (.bin 0x54 x y) (decide (a < b)).toNat := hx.cmp _ hy rfl rfl _ rfl

theorem both {c d : Bool} (hx : Eval v x c.toNat) (hy : Eval v y d.toNat) :
    Eval v (.bin 0x83 x y) (c && d).toNat := by
  cases c <;> cases d <;> exact hx.exactOp _ hy rfl rfl rfl (by decide)

theorem add (hx : Eval v x a) (hy : Eval v y b) :
    Eval v (.bin 0x7c x y) ((a+b)%2^64) := hx.op _ hy rfl rfl rfl

theorem sub (hx : Eval v x a) (hy : Eval v y b) :
    Eval v (.bin 0x7d x y) (wide.encode ((a : Int)-b)) := by
  have eq : wide.encode ((a : Int)-b) = (2^64+a-b)%2^64 := by
    have h : b ≤ 2^64 + a := Nat.le_trans (Nat.le_of_lt hy.lt) (Nat.le_add_right ..)
    change _ = (2^64+a-b)%wide.modulus
    rw [← Integer.encode_nat wide (2^64+a-b),Int.ofNat_sub h,Int.natCast_add,
      Int.add_sub_assoc]
    exact congrArg Int.toNat (Int.add_emod_left _ _).symm
  rw [eq]; exact hx.op _ hy rfl rfl rfl

theorem rem (hx : Eval v x a) (hy : Eval v y b) (pos : 0 < b) :
    Eval v (.bin 0x82 x y) (a%b) := by
  apply hx.exactOp _ hy rfl rfl _ (Nat.lt_trans (Nat.mod_lt _ pos) hy.lt)
  change Numeric.integer 64 9 a b = _
  simp only [Numeric.integer,Nat.ne_of_gt pos,and_false,ite_false]; rfl

theorem cut (hx : Eval v x a) (w : Size t) :
    Eval v (.cut t.bits x) (a%t.modulus) := by
  unfold Expr.cut
  split
  · next eq =>
    rw [Integer.modulus,eq,Nat.mod_eq_of_lt hx.lt]; exact hx
  · next ne =>
    have lt : t.modulus < 2^64 := narrow_limit (Nat.lt_of_le_of_ne w.le ne)
    exact hx.rem (lit lt) (Nat.two_pow_pos _)

theorem cutInt (hx : Eval v x (wide.encode u)) (w : Size t) :
    Eval v (.cut t.bits x) (t.encode u) := by
  rw [← nested_mod w]; exact hx.cut w

theorem extend (hx : Eval v x a) (w : Size t) (ha : a < t.modulus) :
    Eval v (.extend t x) (wide.encode (t.value a)) := by
  unfold Expr.extend
  by_cases eq : t.bits = 64
  · rw [Integer.bitcast (dst := wide) eq ha]
    simp only [eq,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,ite_false]
    exact hx
  have narrow := Nat.lt_of_le_of_ne w.le eq
  cases sign : t.signed with
  | false => rw [Integer.extend_unsigned sign narrow ha]; exact hx
  | true =>
    have lt : t.modulus < 2^64 := narrow_limit narrow
    have h := (hx.ge (lit w.half)).choose (hx.sub (lit lt)) hx
    simp only [bne_iff_ne.mpr eq,Bool.and_true,ite_true]
    unfold Integer.value
    simp only [sign,Bool.true_and]
    split
    · next yes => rwa [ite_eq_left yes] at h
    · next no =>
      rw [Integer.encode_nat,Nat.mod_eq_of_lt (show a < wide.modulus from hx.lt)]
      rwa [ite_eq_right no] at h

theorem signed (hx : Eval v x a) (w : Size t) (ha : a < t.modulus) (s : t.signed = true) :
    ∃ z, Eval v (.extend t x) z ∧ signedWord 64 z = t.value a := by
  refine ⟨_,hx.extend w ha,Integer.value_encode (t := wide) (by decide) ?_⟩
  have h := (Integer.fits_iff ..).mp (Integer.value_fits w.pos ha)
  rw [ite_eq_left s] at h
  have le : (↑(t.modulus/2) : Int) ≤ ↑(wide.modulus/2) :=
    Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.pow_le_pow_right (by decide) w.le))
  exact (Integer.fits_iff ..).mpr ⟨Int.le_trans (Int.neg_le_neg le) h.1,Int.lt_of_lt_of_le h.2 le⟩

end Eval
end Oath.Wasm.Structural
