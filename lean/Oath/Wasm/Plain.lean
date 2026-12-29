import Oath.Wasm.Words

namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Integer Values bits plain)
set_option backward.match.sparseCases false

variable {v : Values} {x y : Expr} {a b k n : Nat} {t : Integer}

theorem padded_bits {f : Bool → Bool → Bool} (zero : f false false = false)
    {i j : Nat} (le : i ≤ j) (ha : a < 2^i) (hb : b < 2^i) : bits f j a b = bits f i a b := by
  induction i generalizing a b j with
  | zero =>
    have az := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)
    have bz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)
    subst a; subst b
    clear le
    induction j with
    | zero => rfl
    | succ j ih =>
      change (f false false).toNat + 2 * bits f j 0 0 = _
      rw [ih,zero]; rfl
  | succ i ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      rw [Nat.pow_succ] at ha hb
      rw [bits,bits,ih (Nat.le_of_succ_le_succ le)
        ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr ha)
        ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hb)]

theorem add_encoding (ha : a < t.modulus) (hb : b < t.modulus) :
    t.encode (t.value a + t.value b) = (a+b)%t.modulus := by
  rw [Integer.encode,Int.add_emod,Integer.value_mod ha,Integer.value_mod hb,
    ← Int.natCast_add,← Int.natCast_emod,Int.toNat_natCast]

theorem sub_encoding (ha : a < t.modulus) (hb : b < t.modulus) :
    t.encode (t.value a - t.value b) = t.encode ((a : Int)-b) := by
  rw [Integer.encode,Int.sub_emod,Integer.value_mod ha,Integer.value_mod hb]; rfl

theorem mul_encoding (ha : a < t.modulus) (hb : b < t.modulus) :
    t.encode (t.value a * t.value b) = (a*b)%t.modulus := by
  rw [Integer.encode,Int.mul_emod,Integer.value_mod ha,Integer.value_mod hb,
    ← Int.natCast_mul,← Int.natCast_emod,Int.toNat_natCast]

theorem unsigned_value (h : t.signed = false) (a : Nat) : t.value a = (a : Int) := by
  simp only [Integer.value,h,Bool.false_and,Bool.false_eq_true,ite_false]

namespace Eval

theorem wrap (w : Size t) (hx : Eval v x (a%2^64)) : Eval v (x.cut t.bits) (a%t.modulus) := by
  rw [← Nat.mod_mod_of_dvd a (show t.modulus ∣ 2^64 from Nat.pow_dvd_pow 2 w.le)]
  exact hx.cut w

theorem sum (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) :
    Eval v (.cut t.bits (.bin 0x7c x y)) (t.encode (t.value a + t.value b)) := by
  rw [add_encoding ha hb]; exact wrap w (hx.add hy)

theorem difference (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) :
    Eval v (.cut t.bits (.bin 0x7d x y)) (t.encode (t.value a - t.value b)) := by
  rw [sub_encoding ha hb]; exact (hx.sub hy).cutInt w

theorem product (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) :
    Eval v (.cut t.bits (.bin 0x7e x y)) (t.encode (t.value a * t.value b)) := by
  rw [mul_encoding ha hb]; exact wrap w (hx.op _ hy rfl rfl rfl)

theorem complement (w : Size t) (hx : Eval v x a) (ha : a < t.modulus) :
    Eval v (.bin 0x7d (.lit (t.modulus-1)) x) (t.modulus-1-a) := by
  have lt := Nat.lt_of_le_of_lt (Nat.sub_le (t.modulus-1) a) w.last
  have eq := (lit w.last).sub hx
  rw [← Int.ofNat_sub (Nat.le_sub_one_of_lt ha),Integer.encode_nat,
    Nat.mod_eq_of_lt (show t.modulus-1-a < wide.modulus from lt)] at eq
  exact eq

theorem negate (w : Size t) (hx : Eval v x a) (ha : a < t.modulus) :
    Eval v (.cut t.bits (.bin 0x7d (.lit 0) x)) (t.encode (-t.value a)) := by
  rw [(BIR.Generic.wrapping_arithmetic ha ha).2.2.2,← Int.zero_sub]
  exact (zero.sub hx).cutInt w

theorem left (w : Size t) (hx : Eval v x a) (hy : Eval v y b) (count : b < t.bits) :
    Eval v (.cut t.bits (.bin 0x86 x y)) ((a*2^b)%t.modulus) := by
  apply wrap w
  apply hx.op _ hy rfl rfl
  change Calculation.exact (a*2^(b%64)) = _
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le count w.le)]

theorem right (w : Size t) (hx : Eval v x a) (hy : Eval v y b) (ha : a < t.modulus)
    (count : b < t.bits) :
    Eval v (.cut t.bits (.bin (if t.signed then 0x87 else 0x88) (x.extend t) y))
      (t.encode (t.value a / 2^b)) := by
  have small := Nat.lt_of_lt_of_le count w.le
  cases s : t.signed with
  | false =>
    rw [unsigned_value s,show (2 : Int)^b = ↑(2^b : Nat) from rfl,← Int.natCast_ediv,Integer.encode_nat]
    apply wrap w
    have eq : x.extend t = x := by rw [Expr.extend,s]; rfl
    rw [eq]
    have op : Numeric.two 0x88 a b = .exact (a/2^(b%64)) := rfl
    rw [Nat.mod_eq_of_lt small] at op
    exact hx.op _ hy rfl rfl op
  | true =>
    obtain ⟨z,hz,val⟩ := hx.signed w ha s
    apply cutInt _ w
    have op : Numeric.two 0x87 z b = .exact (wide.encode (signedWord 64 z / 2^(b%64))) := rfl
    rw [Nat.mod_eq_of_lt small,val] at op
    exact hz.exactOp _ hy rfl rfl op (wide.encode_range _)

theorem orders (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) :
    let c := fun signed unsigned =>
      Expr.bin (if t.signed then signed else unsigned) (x.extend t) (y.extend t)
    Eval v (c 0x53 0x54) (decide (t.value a < t.value b)).toNat ∧
    Eval v (c 0x57 0x58) (decide (t.value a ≤ t.value b)).toNat ∧
    Eval v (c 0x55 0x56) (decide (t.value a > t.value b)).toNat ∧
    Eval v (c 0x59 0x5a) (decide (t.value a ≥ t.value b)).toNat := by
  dsimp only
  cases s : t.signed with
  | true =>
    obtain ⟨u,hu,ua⟩ := hx.signed w ha s
    obtain ⟨v,hv,vb⟩ := hy.signed w hb s
    rw [← ua,← vb]
    exact ⟨hu.cmp _ hv rfl rfl _ rfl,hu.cmp _ hv rfl rfl _ rfl,
      hu.cmp _ hv rfl rfl _ rfl,hu.cmp _ hv rfl rfl _ rfl⟩
  | false =>
    simp only [unsigned_value s,Expr.extend,s,Bool.false_and,Bool.false_eq_true,ite_false,
      gt_iff_lt,ge_iff_le,Int.ofNat_lt,Int.ofNat_le]
    exact ⟨hx.cmp _ hy rfl rfl _ rfl,hx.cmp _ hy rfl rfl _ rfl,
      hx.cmp _ hy rfl rfl _ rfl,hx.cmp _ hy rfl rfl _ rfl⟩

theorem binary_value (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (result : plain t k a b = some n) (lowered : binary t k x y = some z) : Eval v z n := by
  obtain ⟨ha,hb,lt⟩ := BIR.Generic.plain_range w.pos result
  have eq : t.value a = t.value b ↔ a = b := by
    refine ⟨fun h => ?_,congrArg t.value⟩
    rw [← Integer.encode_value ha,h,Integer.encode_value hb]
  obtain ⟨less,le,gt,ge⟩ := orders w hx hy ha hb
  have shift := hy.rem (lit w.count) w.pos
  have count := Nat.mod_lt b w.pos
  unfold binary at lowered
  dsimp only at lowered
  split at lowered <;> cases lowered
  all_goals
    simp only [plain,guard,ha,hb,and_self,ite_true,bind,Option.bind,Option.pure_def] at result
    cases result
  · exact sum w hx hy ha hb
  · exact difference w hx hy ha hb
  · exact product w hx hy ha hb
  · rw [← padded_bits (f := (· && ·)) rfl w.le ha hb]
    exact hx.exactOp _ hy rfl rfl rfl (BIR.Generic.bits_range ..)
  · rw [← padded_bits (f := (· || ·)) rfl w.le ha hb]
    exact hx.exactOp _ hy rfl rfl rfl (BIR.Generic.bits_range ..)
  · rw [← padded_bits (f := (· != ·)) rfl w.le ha hb]
    exact hx.exactOp _ hy rfl rfl rfl (BIR.Generic.bits_range ..)
  · simp only [eq]; exact hx.equal hy
  · simp only [ne_eq,eq]; exact hx.diff hy
  · exact less
  · exact le
  · exact gt
  · exact ge
  · rw [Nat.shiftLeft_eq]; exact left w hx shift count
  · exact right w hx shift ha count

end Eval
end Oath.Wasm.Structural
