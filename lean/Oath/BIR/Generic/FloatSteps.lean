import Oath.BIR.Generic.Scalar

/- Scalar floating operations have one successor, including at a NaN.
   The same statements cover words supplied by the open packet interface:
   each operand is checked again at the actual instruction. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

-- Splitting a bounded word into sign and magnitude is lossless,
-- irrespective of the exponent or payload.
theorem FP.sign_mag (f : FP) (raw : a < 2^f.width) :
    f.sign (f.negative a) (f.mag a) = a := by
  have size : 2^f.width = f.signBit + f.signBit := by cases f <;> decide
  rw [size] at raw
  by_cases neg : f.signBit ≤ a
  · have small : a - f.signBit < f.signBit :=
      Nat.lt_of_add_lt_add_left (by rw [Nat.add_sub_of_le neg]; exact raw : f.signBit + (a - f.signBit) < _)
    simp [sign,negative,neg,mag,Nat.mod_eq_sub_mod neg,Nat.mod_eq_of_lt small,Nat.add_sub_of_le neg]
  · simp [sign,negative,neg,mag,Nat.mod_eq_of_lt (Nat.lt_of_not_ge neg)]

theorem FP.negate_twice (f : FP) (raw : a < 2^f.width) : f.negate (f.negate a) = a := by
  have small := f.mag_lt a
  have signs (b : Bool) : f.negative (f.sign b (f.mag a)) = b ∧
      f.mag (f.sign b (f.mag a)) = f.mag a := by
    cases b
    · exact ⟨decide_eq_false (Nat.not_le.mpr small),Nat.mod_eq_of_lt small⟩
    · exact ⟨decide_eq_true (Nat.le_add_right ..),(Nat.add_mod_left ..).trans (Nat.mod_eq_of_lt small)⟩
  unfold negate
  rw [(signs _).1,(signs _).2,Bool.not_not,f.sign_mag raw]

theorem FP.Op.eval_width {op : FP.Op} (ok : op.eval s = some v) : v < 2^op.width := by
  cases op with
  | bitcast => exact (operand_iff.mp ok).2
  | move =>
    simp [eval,guard,Option.bind_eq_some_iff] at ok
    exact ok.2
  | neg f x =>
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact f.negate_lt a
  | binary f tag x y =>
    simp [eval,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,a,_,b,_,rfl⟩ := ok
    simp only [width]
    split
    · next cmp => exact f.comparison_lt a b cmp
    · exact f.binary_lt ..
  | math f tag x =>
    simp [eval,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,a,_,rfl⟩ := ok
    exact f.math_lt ..
  | fromInt f t x =>
    obtain ⟨a,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact f.round_lt ..
  | toInt f t x =>
    obtain ⟨a,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact f.toInt_lt ..
  | convert src dst x =>
    simp [eval,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,a,_,rfl⟩ := ok
    exact src.convert_lt ..

theorem FP.Op.step {op : FP.Op} (hit : fetch p (point s) = some i) (act : i.action = .fp d op)
    (ok : op.eval s = some v) (w : World) :
    let t := s.write d (.word v) op.kill
    (∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run t,w)) ∧ v < 2^op.width ∧
      t.frame.get d = some (.word v) ∧ t.id = s.id ∧ t.saved = s.saved ∧
      t.frame.block = s.frame.block ∧ t.frame.pc = s.frame.pc+1 ∧
      ∀ y, y ≠ d → t.frame.get y = if some y = op.kill then none else s.frame.get y := by
  intro t
  have run : execute p w.mode s w.memory i = .tick (.run t) w.memory := by
    simp only [execute,act,ok,t]
  exact ⟨fun _ => tick_iff hit w run,eval_width ok,by simp [t,Stack.write,Frame.write],
    rfl,rfl,rfl,rfl,fun _ ne => by simp only [t,Stack.write,Frame.write,ite_eq_right ne]⟩

theorem FP.Op.refused {op : FP.Op} (hit : fetch p (point s) = some i)
    (act : i.action = .fp d op) (bad : op.eval s = none) (w : World) :
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      j = (.stop s .unsupported,{w with memory := w.memory.unwind}) := by
  have run : execute p w.mode s w.memory i = finish s w.memory .unsupported := by
    simp only [execute,act,bad]
  exact fun _ => tick_iff hit w run

theorem FP.move_iff (s : State) (f : FP) (src : Loc) (take : Bool) :
    (FP.Op.move f src take).eval s = some n ↔ s.frame.get src = some (.word n) ∧ n < 2^f.width := by
  simp [Op.eval,guard,Option.bind_eq_some_iff]
  cases s.frame.get src with
  | none => simp
  | some v => cases v <;> simp

theorem FP.binary_iff (s : State) (f : FP) :
    (FP.Op.binary f tag x y).eval s = some v ↔
      ((16 ≤ tag ∧ tag ≤ 19) ∨ (21 ≤ tag ∧ tag ≤ 26)) ∧
      ∃ a b, operand s f.width x = some a ∧ operand s f.width y = some b ∧ f.binary tag a b = v := by
  have tags : binaryTag tag = true ↔ ((16 ≤ tag ∧ tag ≤ 19) ∨ (21 ≤ tag ∧ tag ≤ 26)) :=
    decide_eq_true_iff
  rw [← tags]
  cases h : binaryTag tag <;> simp [Op.eval,h,guard,Option.bind_eq_some_iff]

theorem FP.math_iff (s : State) (f : FP) :
    (FP.Op.math f tag x).eval s = some v ↔
      tag < 5 ∧ ∃ a, operand s f.width x = some a ∧ f.math tag a = v := by
  simp [Op.eval,guard,Option.bind_eq_some_iff]

-- This is a pair of machine steps on the original code. The source and
-- intermediate registers may coincide. No classification of n is needed.
theorem FP.bitcast_roundtrip (hit : fetch p (point s) = some i)
    (forward : i.action = .fp (.reg d) (.bitcast f x))
    (read : operand s f.width x = some n)
    (next : fetch p (point (write s d n)) = some j)
    (back : j.action = .fp (.reg r) (.bitcast f d)) (w : World) :
    let t := write (write s d n) r n
    Reachable p (.run s,w) (.run t,w) ∧ word t r = some n ∧
      (∀ y, y ≠ .reg r → y ≠ .reg d → t.frame.get y = s.frame.get y) := by
  have live := operand_iff.mpr ⟨(write_frame s d n).1,(operand_iff.mp read).2⟩
  have a := (Op.step hit forward read w).1
  have b := (Op.step next back live w).1
  have first : Reachable p (.run s,w) (.run (write s d n),w) := .step .start ((a _).mpr rfl)
  exact ⟨.step first ((b _).mpr rfl),(write_frame ..).1,fun y nr nd => by
    simp [write,Stack.write,Frame.write,nr,nd]⟩

namespace V31
variable {l : Layout} {f : FP} {t : Integer}

theorem float_literal (dst : l.reg d = some (.float f.width)) :
    literal l d (.float f.width) n = if n < 2^f.width then plainOp (.literal d n) else none := by
  have ok : FP.ofWidth f.width = some f := FP.ofWidth_iff.mpr rfl
  delta literal
  by_cases small : n < 2^f.width <;> simp [dst,ok,guard,small] <;> rfl

theorem float_unary (src : nth l.regs x = some ty) (dst : nth l.regs d = some ty)
    (kind : nth l.types ty = some (.float f.width)) (span : Wire.Span) :
    unaryOp l d ty k x span = (if k = 2 then plainOp (.fp (.reg d) (.neg f x)) else none) ∧
    mathOp l d (.float f.width) k x =
      (if k < 5 then plainOp (.fp (.reg d) (.math f k x)) else none) := by
  have ok : FP.ofWidth f.width = some f := FP.ofWidth_iff.mpr rfl
  constructor
  · delta unaryOp
    rw [kind]
    by_cases h : k = 2 <;> simp [src,dst,ok,h]
  · delta mathOp
    by_cases h : k < 5 <;> simp [Layout.reg,src,dst,kind,ok,guard,h] <;> rfl

theorem float_binary (left : nth l.regs x = some ty) (right : nth l.regs y = some ty)
    (kind : nth l.types ty = some (.float f.width)) (span : Wire.Span) :
    binaryOp l d ty k x y span =
      if FP.binaryTag k ∧ (if 21 ≤ k then l.reg d = some .boolean else nth l.regs d = some ty)
      then plainOp (.fp (.reg d) (.binary f k x y)) else none := by
  have ok : FP.ofWidth f.width = some f := FP.ofWidth_iff.mpr rfl
  delta binaryOp
  rw [kind]
  cases FP.binaryTag k
  · simp [left,right,ok]
  · by_cases cmp : 21 ≤ k
    · by_cases dst : l.reg d = some .boolean <;> simp [left,right,ok,cmp,dst]
    · by_cases dst : nth l.regs d = some ty <;> simp [left,right,ok,cmp,dst]

theorem float_convert {g : FP} (src : nth l.types a = some (.float f.width))
    (dst : nth l.types b = some (.float g.width)) (xTy : nth l.regs x = some a)
    (dTy : nth l.regs d = some b) :
    castOp l d a b k x =
      if (k = 7 ∧ f = .f32 ∧ g = .f64) ∨ (k = 8 ∧ f = .f64 ∧ g = .f32) then
        plainOp (.fp (.reg d) (.convert f g x)) else none := by
  rw [castOp,ite_eq_left ⟨xTy,dTy⟩,src,dst]
  cases f <;> cases g <;> simp [FP.width,FP.ofWidth,guard] <;> repeat' split
  all_goals first | rfl | contradiction

theorem floatBits_adequate (src : nth l.types a = some (.number t))
    (dst : nth l.types b = some (.float f.width)) (xTy : nth l.regs x = some a)
    (dTy : nth l.regs d = some b) :
    (castOp l d a b 9 x = plainOp (.fp (.reg d) (.bitcast f x)) ↔ t.bits = f.width) ∧
    (castOp l x b a 9 d = plainOp (.fp (.reg x) (.bitcast f d)) ↔ t.bits = f.width) := by
  have ok : FP.ofWidth f.width = some f := FP.ofWidth_iff.mpr rfl
  by_cases same : t.bits = f.width <;>
    simp [castOp,xTy,dTy,src,dst,floatCast,ok,guard,same,plainOp,show (failure : Option Unit) = none from rfl]

theorem floatCast_checked (src : nth l.types a = some (.number t))
    (dst : nth l.types b = some (.float f.width)) (xTy : nth l.regs x = some a)
    (dTy : nth l.regs d = some b) (size : t.bits = 8 ∨ t.bits = 16 ∨ t.bits = 32 ∨ t.bits = 64) :
    (castOp l d a b k x = plainOp (.fp (.reg d) (.fromInt f t x)) ↔ k = if t.signed then 3 else 4) ∧
    (castOp l x b a k d = plainOp (.fp (.reg x) (.toInt f t d)) ↔ k = if t.signed then 5 else 6) ∧
    ∀ n, n < t.modulus → (t.value n).natAbs < 2^127 := by
  have bound : t.bits ≤ 64 := by rcases size with h | h | h | h <;> rw [h] <;> decide
  have ok : FP.ofWidth f.width = some f := FP.ofWidth_iff.mpr rfl
  refine ⟨?_,?_,fun _ => floatCast_range bound⟩
  all_goals
    by_cases bits : k = 9
    · subst k
      cases t.signed <;> by_cases same : t.bits = f.width <;>
        simp [castOp,xTy,dTy,src,dst,floatCast,ok,guard,same,plainOp,show (failure : Option Unit) = none from rfl]
    · simp [castOp,xTy,dTy,src,dst,floatCast,ok,guard,bits,size,plainOp,Option.bind_eq_some_iff]

theorem floatCast_frame (hit : fetch p (point s) = some i)
    (act : i.action = .fp (.reg d) (.fromInt f t x)) (read : operand s t.bits x = some n) (w : World) :
    let v := f.fromInt (t.value n)
    (∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run (write s d v),w)) ∧
      v < 2^f.width ∧ (write s d v).saved = s.saved ∧
      ∀ y, y ≠ .reg d → (write s d v).frame.get y = s.frame.get y := by
  have ok : (FP.Op.fromInt f t x).eval s = some (f.fromInt (t.value n)) := by
    simp [FP.Op.eval,read]
  exact ⟨(FP.Op.step hit act ok w).1,FP.Op.eval_width ok,rfl,fun _ ne => (assign_frame s _ _ _ ne).1⟩

end V31
end Oath.BIR.Generic
