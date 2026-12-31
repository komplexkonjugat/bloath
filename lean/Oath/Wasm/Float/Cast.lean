import Oath.Wasm.Float.Numeric

/- Blood truncates toward zero and saturates at the destination width.
   For narrow destinations, clamp the unsigned truncated magnitude, then
   restore the sign modulo the destination modulus. This handles both
   infinities and both signs of NaN. No intermediate float conversion. -/
namespace Oath.Wasm.Structural.Float
open BIR (Loc)
open BIR.Generic (FP Integer Values)
open Linear (Seq raw_bits)
open Heap (Atom Known)
set_option backward.match.sparseCases false

-- Substitute deterministic stack computations at the leaves of the
-- integer expression judgement. Neither leaf makes a payload choice.
def expr (get : Loc → Types → Seq) : Expr → Types → Seq
  | .read x,ts => get x ts
  | .lit n,ts => [(i64 n,ts)]
  | .bin k x y,ts =>
    expr get x ts ++ expr get y (.i64::ts) ++
      ([(.numeric k,.i64::.i64::ts)] ++ if k ≤ 0x5a then extend ts else [])
  | .choose z x y,ts =>
    expr get x ts ++ expr get y (.i64::ts) ++ expr get z (.i64::.i64::ts)
      ++ wrap (.i64::.i64::ts) ++ [(.select none,.i32::.i64::.i64::ts)]

variable {c : Site} {ls : Locals} {xs : Stack} {f : FP} {a b k n z : Nat}
  {x : Atom} {v : Values} {t : Integer} {e : Expr}

theorem computed (ok : compute k a b = some z) :
    Exact c ls (raw b::raw a::xs)
      ([(.numeric k,.i64::.i64::types xs)] ++ if k ≤ 0x5a then extend (types xs) else [])
      ls (raw z::xs) := by
  have op := Structural.computed (c := c) (ls := ls) (fs := []) (ops := []) ok (xs := xs)
  split
  · next le =>
    have small := op.2
    rw [ite_eq_left le] at small
    refine Exact.seq (ys := flag z::xs) (mid := ls) (.pure ?_) (.extend small)
    intro rest
    have h := (Structural.computed (c := c) (ls := ls) (fs := []) (ops := rest) ok (xs := xs)).1
    rw [ite_eq_left le] at h; exact h
  · next gt =>
    rw [List.append_nil]
    apply Exact.pure
    intro rest
    have h := (Structural.computed (c := c) (ls := ls) (fs := []) (ops := rest) ok (xs := xs)).1
    rw [ite_eq_right gt] at h; exact h

theorem expression {get : Loc → Types → Seq}
    (reads : ∀ i w, (v i).bind BIR.Generic.Datum.asWord = some w →
      ∀ tail, Exact c ls tail (get i (types tail)) ls (raw w::tail))
    (ok : e.eval v = some n) : Exact c ls xs (expr get e (types xs)) ls (raw n::xs) := by
  induction e generalizing n xs with
  | read i => exact reads i n ok xs
  | lit a =>
    rw [Expr.eval] at ok
    split at ok
    · cases ok; exact .pure (fun _ => literal_word (by assumption))
    · contradiction
  | bin k x y ix iy =>
    obtain ⟨_,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,hy,op⟩ := Option.bind_eq_some_iff.mp rest
    exact ((ix hx).seq (iy hy)).seq (computed op)
  | choose cond x y ic ix iy =>
    obtain ⟨a,hx,r⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hy,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨d,hz,eq⟩ := Option.bind_eq_some_iff.mp r
    cases eq
    have cast : Exact c ls (raw d::raw b::raw a::xs) (wrap (.i64::.i64::types xs)) ls
        (flag (raw d).bits::raw b::raw a::xs) := .pure (fun _ => rfl)
    refine ((((ix hx).seq (iy hy)).seq (ic hz)).seq cast).seq (.pure ?_)
    intro rest
    change some (Plan.tick (c.atOps ls [] rest
      ((if (flag (raw d).bits).bits = 0 then raw b else raw a)::xs))) = _
    split <;> rfl

def intOp (f : FP) (sgn : Bool) :=
  if f = .f32 then (if sgn then 0xb4 else 0xb5) else (if sgn then 0xb9 else 0xba)
def fromInt (f : FP) (t : Integer) (x : Atom) :=
  expr (fun _ ts => x.read ts) (.extend t (reg 0)) [] ++
    [(.numeric (intOp f t.signed),[.i64])] ++ pack f

theorem from_int (f : FP) (h : Known c ls n x a) (small : a < t.modulus) (w : Size t) :
    Exact c ls [] (fromInt f t x) ls [raw (f.fromInt (t.value a))] := by
  let values : Values := fun _ => some (.word a)
  have base : Eval values (reg 0) a := ⟨rfl,h.1⟩
  have ext : ∃ z, Eval values (.extend t (reg 0)) z ∧ (Integer.mk 64 t.signed).value z = t.value a := by
    cases sg : t.signed
    · refine ⟨a,?_,?_⟩
      · simp only [Expr.extend,sg,Bool.false_and,Bool.false_eq_true,ite_false]; exact base
      · exact (unsigned_value rfl _).trans (unsigned_value sg _).symm
    · exact base.signed w small sg
  obtain ⟨z,ok,eq⟩ := ext
  have arg : Exact c ls [] (expr (fun _ ts => x.read ts) (.extend t (reg 0)) []) ls [raw z] :=
    expression (fun _ _ hit _ => by cases hit; exact load h) ok.eq
  have op : Numeric.effect (intOp f t.signed) = some (Numeric.unary .i64 (floatType f)) := by
    cases f <;> cases t.signed <;> rfl
  have val : Numeric.one (intOp f t.signed) (raw z).bits = .exact (f.fromInt (t.value a)) := by
    rw [raw_bits ok.lt,← eq]; cases f <;> cases t.signed <;> rfl
  exact (arg.seq (unary op val)).seq (.pack (f.round_lt ..))

def satOp (f : FP) (sgn : Bool) :=
  if f = .f32 then (if sgn then 4 else 5) else (if sgn then 6 else 7)
def sat (f : FP) (sgn : Bool) (ts : Types := []) : Seq :=
  [(.saturating (satOp f sgn),floatType f::ts)]

theorem saturate (sgn : Bool) (h : a < 2^f.width) :
    Exact c ls (bits f a::xs) (sat f sgn (types xs)) ls (raw (f.toInt 64 sgn a)::xs) := by
  apply Exact.pure
  intro rest
  suffices some (Plan.tick (c.atOps ls [] rest (raw (f.toInt 64 sgn (bits f a).bits)::xs))) =
      some (.tick (c.atOps ls [] rest (raw (f.toInt 64 sgn a)::xs))) by
    cases f <;> cases sgn <;> exact this
  rw [bit_value h]

def limit (x : Expr) (upper : Nat) : Expr :=
  .choose (.bin 0x5a x (.lit upper)) (.lit upper) x
def clamp (f : FP) (t : Integer) : Expr :=
  let magnitude := Expr.read (.slot 0)
  let sign := Expr.bin 0x5a (reg 0) (.lit f.signBit)
  let half := t.modulus/2
  let neg := Expr.cut t.bits (.bin 0x7d (.lit t.modulus) (limit magnitude half))
  .choose sign (if t.signed then neg else .lit 0)
    (limit magnitude ((if t.signed then half else t.modulus)-1))

def magnitude (f : FP) (a : Nat) := f.toInt 64 false (f.mag a)

theorem limited (val : Eval v e a) (lt : b < 2^64) : Eval v (limit e b) (min a b) := by
  have h := (val.ge (.lit lt)).choose (.lit lt) val
  rw [Nat.min_comm,Nat.min_def]
  simp only [decide_eq_true_eq] at h; exact h

theorem magnitude_min (f : FP) (a : Nat) (cap : z < 2^64) (bound : z ≤ b)
    (ok : ¬ f.infinity < f.mag a) :
    min (magnitude f a) z = min (if f.mag a = f.infinity then b else f.units (f.mag a) / f.scale) z := by
  have pos : f.negative (f.mag a) = false := decide_eq_false (Nat.not_le.mpr (f.mag_lt _))
  have mag : f.mag (f.mag a) = f.mag a := Nat.mod_mod ..
  simp only [magnitude,FP.toInt,mag,pos,ite_eq_right ok,Bool.false_eq_true,ite_false]
  rw [Nat.min_assoc,Nat.min_eq_right (Nat.le_sub_one_of_lt cap)]
  split
  · rw [Nat.min_eq_right (Nat.le_of_lt cap),Nat.min_eq_right bound]
  · rfl

def inputs (f : FP) (a : Nat) : Values
  | .reg _ => some (.word a)
  | .slot _ => some (.word (magnitude f a))

theorem clamp_value (f : FP) (ha : a < 2^f.width) (w : Size t) (lt : t.bits < 64) :
    Eval (inputs f a) (clamp f t) (f.toInt t.bits t.signed a) := by
  let m := t.modulus
  let z := magnitude f a
  let cap := (if t.signed then m/2 else m)-1
  have fits := narrow_limit lt
  have half : m/2 ≤ m := Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    (by rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)))
  have upper : cap ≤ m := Nat.le_trans (Nat.sub_le ..) (by split; exact half; exact Nat.le_refl _)
  have arg : Eval (inputs f a) (reg 0) a := ⟨rfl,room ha⟩
  have absArg : Eval (inputs f a) (.read (.slot 0)) z := ⟨rfl,f.toInt_lt ..⟩
  have test := arg.ge (.lit (show f.signBit < 2^64 by cases f <;> decide))
  have pos := limited absArg (Nat.lt_of_le_of_lt upper fits)
  have neg := ((Eval.lit fits).sub (limited absArg w.half)).cutInt w
  have eq : t.encode ((m : Int) - min z (m/2)) = (m - min z (m/2)) % m := by
    rw [← Int.ofNat_sub (Nat.le_trans (Nat.min_le_right ..) half),Integer.encode_nat]
  rw [eq] at neg
  have side : Eval (inputs f a)
      (if t.signed then Expr.cut t.bits (.bin 0x7d (.lit m) (limit (.read (.slot 0)) (m/2))) else .lit 0)
      (if t.signed then (m-min z (m/2))%m else 0) := by
    split; exact neg; exact .zero
  have result := test.choose side pos
  change Eval _ (clamp f t) (if f.negative a then (if t.signed then (m-min z (m/2))%m else 0)
    else min z cap) at result
  by_cases bad : f.infinity < f.mag a
  · have zero : z = 0 := by
      have mag : f.mag (f.mag a) = f.mag a := Nat.mod_mod ..
      simp only [z,magnitude,FP.toInt,mag,ite_eq_left bad]
    simp only [zero,Nat.zero_min,Nat.sub_zero,Nat.mod_self,ite_self] at result
    simp only [FP.toInt,ite_eq_left bad]; exact result
  · rw [show z = magnitude f a from rfl,magnitude_min _ _ w.half half bad,
      magnitude_min _ _ (Nat.lt_of_le_of_lt upper fits) upper bad] at result
    simp only [FP.toInt,ite_eq_right bad]; exact result

def leaves (f : FP) (x : Atom) : Loc → Types → Seq
  | .reg _,ts => x.read ts
  | .slot _,ts => read f x ts ++ [(.numeric (mathOp f 1),floatType f::ts)] ++ sat f false ts

def toInt (f : FP) (t : Integer) (x : Atom) :=
  if t.bits = 64 then read f x ++ sat f t.signed else expr (leaves f x) (clamp f t) []

theorem to_int (h : Known c ls n x a) (ha : a < 2^f.width) (w : Size t) :
    Exact c ls [] (toInt f t x) ls [raw (f.toInt t.bits t.signed a)] := by
  unfold toInt
  split
  · next eq => rw [eq]; exact (read_float h ha).seq (saturate _ ha)
  · next ne =>
    refine expression (v := inputs f a) ?_ (clamp_value f ha w (Nat.lt_of_le_of_ne w.le ne)).eq
    rintro (_|_) _ hit tail <;> cases hit
    · exact load h
    · have op : Numeric.effect (mathOp f 1) = some (Numeric.unary (floatType f) (floatType f)) := by
        cases f <;> rfl
      have eq : Numeric.one (mathOp f 1) (bits f a).bits = .exact (f.mag a) := by
        rw [bit_value ha]; cases f <;> rfl
      exact ((read_float h ha).seq (unary op eq)).seq (saturate false (f.math_lt 1 a))

end Oath.Wasm.Structural.Float
