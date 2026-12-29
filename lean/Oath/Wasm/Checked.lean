import Oath.Wasm.Multiply

/- A proved operation may omit a guard only on the successful arm of
   calculate. Failure of its source precondition is a proof gap. -/
namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Integer Arithmetic Values calculate)
set_option backward.match.sparseCases false

variable {v : Values} {x y : Expr} {a b k d : Nat} {t : Integer}
  {p : Program} {l : Layout} {proved : Bool}

theorem signed_safe (w : Size t) (s : t.signed = true)
    (ha : a < t.modulus) (hb : b < t.modulus) (nz : b ≠ 0)
    (safe : ¬(a = t.modulus/2 ∧ b = t.modulus-1))
    (ux : wide.value u = t.value a) (vy : wide.value z = t.value b)
    (hu : u < wide.modulus) (hz : z < wide.modulus) :
    z ≠ 0 ∧ ¬(u = wide.modulus/2 ∧ z = wide.modulus-1) := by
  constructor
  · intro eq
    rw [eq,show wide.value 0 = 0 from rfl] at vy
    apply nz
    rw [← Integer.encode_value hb,← vy]
    exact congrArg Int.toNat (Int.zero_emod _)
  · rintro ⟨eq,eq'⟩
    by_cases same : t.bits = 64
    · have typeEq : t = wide := by cases t; congr <;> assumption
      subst t
      apply safe
      exact ⟨(Integer.encode_value ha).symm.trans ((congrArg wide.encode ux.symm).trans
        ((Integer.encode_value hu).trans eq)),(Integer.encode_value hb).symm.trans
        ((congrArg wide.encode vy.symm).trans ((Integer.encode_value hz).trans eq'))⟩
    · have small : t.modulus/2 < wide.modulus/2 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
          (narrow_limit (Nat.lt_of_le_of_ne w.le same))
      have fit := (Integer.fits_iff ..).mp (Integer.value_fits w.pos ha)
      rw [ite_eq_left s] at fit
      rw [eq,(BIR.Generic.divrem_min (t := wide) (by decide) rfl).1] at ux
      exact Int.not_lt.mpr fit.1 (ux ▸ Int.neg_lt_neg (Int.ofNat_lt.mpr small))

theorem Eval.divrem (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) (nz : b ≠ 0)
    (safe : t.signed = true → ¬(a = t.modulus/2 ∧ b = t.modulus-1)) :
    Eval v (.cut t.bits (.bin (if t.signed then 0x7f else 0x80) (x.extend t) (y.extend t)))
      (t.encode ((t.value a).tdiv (t.value b))) ∧
    Eval v (.cut t.bits (.bin (if t.signed then 0x81 else 0x82) (x.extend t) (y.extend t)))
      (t.encode ((t.value a).tmod (t.value b))) := by
  cases s : t.signed with
  | false =>
    simp only [Expr.extend,s,Bool.false_and,Bool.false_eq_true,ite_false,unsigned_value s,
      ← Int.ofNat_tdiv,← Int.ofNat_tmod,Integer.encode_nat]
    exact ⟨(hx.divU hy nz).cut w,(hx.rem hy (Nat.pos_of_ne_zero nz)).cut w⟩
  | true =>
    obtain ⟨u,hu,ux⟩ := hx.signed w ha s
    obtain ⟨z,hz,vy⟩ := hy.signed w hb s
    obtain ⟨ne,good⟩ := signed_safe w s ha hb nz (safe s) ux vy hu.lt hz.lt
    rw [← ux,← vy]
    have div : Numeric.two 0x7f u z =
        .exact (wide.encode ((signedWord 64 u).tdiv (signedWord 64 z))) := by
      change Numeric.integer 64 6 u z = _
      change ¬(u = 2^64/2 ∧ z = 2^64-1) at good
      simp only [Numeric.integer,ne,and_false,ite_false,good]
      rfl
    have rem' : Numeric.two 0x81 u z =
        .exact (wide.encode ((signedWord 64 u).tmod (signedWord 64 z))) := by
      change Numeric.integer 64 8 u z = _
      simp only [Numeric.integer,ne,and_false,ite_false]; rfl
    exact ⟨(hu.exactOp _ hz rfl rfl div (wide.encode_range _)).cutInt w,
      (hu.exactOp _ hz rfl rfl rem' (wide.encode_range _)).cutInt w⟩

def Agrees (p : Program) (l : Layout) (v : Values) (d : Nat) (proved : Bool)
    (stmt : Statement) : Except Nat Nat → Prop
  | .ok n => Computes p l v stmt (.write (.reg d) n none)
  | .error k => proved = false → Computes p l v stmt (.trap k)

theorem test_agrees {cond : Bool} {next : Statement} {r : Except Nat Nat}
    (test : Eval v x cond.toNat) (pass : cond = false → Agrees p l v d proved next r) :
    Agrees p l v d proved (if proved then next else .check x k next)
      (if cond then .error k else r) := by
  cases cond
  · have ok := pass rfl
    cases proved
    · cases r with
      | ok => exact Computes.pass test.eq ok
      | error => exact fun _ => Computes.pass test.eq (ok rfl)
    · exact ok
  · intro h
    subst proved; exact .fail test.eq

theorem fits_agrees {u : Int} (test : Eval v x (!t.fits u).toNat)
    (value : Eval v y (t.encode u)) :
    Agrees p l v d proved
      (if proved then .put (.reg d) y else .check x 0 (.put (.reg d) y))
      (if t.fits u then .ok (t.encode u) else .error 0) := by
  have h := test_agrees (p := p) (l := l) (d := d) (proved := proved) (k := 0)
    (next := .put (.reg d) y) (r := .ok (t.encode u)) test
    (fun _ => Computes.write value.eq value.lt)
  cases eq : t.fits u <;> rw [eq] at h <;> exact h

theorem division_agrees (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) (div : Bool) :
    let op := if div then Arithmetic.div else .rem
    Agrees p l v d proved (arithmetic d t op x y proved) (calculate t op a b) := by
  let k := if div then 0x7f else 0x81
  let val := Expr.cut t.bits (.bin (if t.signed then k else k+1) (x.extend t) (y.extend t))
  let n := t.encode (if div then (t.value a).tdiv (t.value b) else (t.value a).tmod (t.value b))
  let bad := Expr.bin 0x83 (.bin 0x51 x (.lit (t.modulus/2))) (.bin 0x51 y (.lit (t.modulus-1)))
  let storeResult := Statement.put (.reg d) val
  let next := if t.signed then
      (if proved then storeResult else Statement.check bad 0 storeResult)
    else storeResult
  let res : Except Nat Nat := if t.signed = true ∧ a = t.modulus/2 ∧ b = t.modulus-1
      then .error 0 else .ok n
  suffices Agrees p l v d proved
      (if proved then next else .check (.bin 0x51 y (.lit 0)) 1 next)
      (if decide (b = 0) then .error 1 else res) by
    simp only [decide_eq_true_eq] at this
    cases div <;> exact this
  apply test_agrees (hy.equal Eval.zero)
  intro pass
  have value (good : t.signed = true → ¬(a = t.modulus/2 ∧ b = t.modulus-1)) :
      Agrees p l v d proved storeResult (.ok n) := by
    obtain ⟨quot,rem⟩ := Eval.divrem w hx hy ha hb (of_decide_eq_false pass) good
    have h : Eval v val n := by cases div <;> first | exact quot | exact rem
    exact Computes.write h.eq h.lt
  unfold next res
  cases s : t.signed
  · exact value (fun h => nomatch s.symm.trans h)
  · have test := (hx.equal (Eval.lit w.half)).both (hy.equal (Eval.lit w.last))
    have h := test_agrees (k := 0) test (fun eq =>
      value (fun _ both => by simp only [decide_eq_true both.1,decide_eq_true both.2] at eq; contradiction))
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    simp only [true_and,ite_true]
    exact h

theorem shift_agrees (w : Size t) (hy : Eval v y b) (n : Nat)
    (value : b < t.bits → Eval v x n) :
    Agrees p l v d proved (if proved then .put (.reg d) x else
      .check (.bin 0x5a y (.lit t.bits)) 2 (.put (.reg d) x))
      (if b < t.bits then .ok n else .error 2) := by
  have h := test_agrees (p := p) (l := l) (proved := proved) (d := d) (k := 2)
    (next := .put (.reg d) x) (r := .ok n) (hy.ge (Eval.lit w.count)) (by
      intro small
      have e := value (Nat.lt_of_not_ge (of_decide_eq_false small))
      exact Computes.write e.eq e.lt)
  by_cases lt : b < t.bits
  · rw [decide_eq_false (Nat.not_le.mpr lt)] at h
    rw [ite_eq_left lt]; exact h
  · rw [decide_eq_true (Nat.le_of_not_gt lt)] at h
    rw [ite_eq_right lt]; exact h

theorem arithmetic_value (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) (op : Arithmetic) :
    Agrees p l v d proved (arithmetic d t op x y proved) (calculate t op a b) := by
  cases op with
  | add => exact fits_agrees (Eval.add_overflow w hx hy ha hb) (Eval.sum w hx hy ha hb)
  | sub => exact fits_agrees (Eval.sub_overflow w hx hy ha hb) (Eval.difference w hx hy ha hb)
  | neg => exact fits_agrees (Eval.neg_overflow w hx ha) (Eval.negate w hx ha)
  | mul => exact fits_agrees (Eval.mul_overflow w hx hy ha hb) (Eval.product w hx hy ha hb)
  | div => exact division_agrees w hx hy ha hb true
  | rem => exact division_agrees w hx hy ha hb false
  | shl =>
    rw [calculate,Nat.shiftLeft_eq]
    exact shift_agrees w hy _ (Eval.left w hx hy)
  | shr => exact shift_agrees w hy _ (Eval.right w hx hy ha)

end Oath.Wasm.Structural
