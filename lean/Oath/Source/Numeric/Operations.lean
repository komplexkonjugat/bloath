import Oath.Source.Numeric.Frames

/- Connect source arithmetic and lane choices to the live operands.
   The choice is made at the operation itself. No later copy, sign
   change, bitcast or select can choose a different NaN encoding. -/
namespace Oath.Source.Numeric
open BIR.Generic
set_option backward.match.sparseCases false

theorem Real.agrees {op : Real} (valid : op.valid = true)
    (left : operand s op.input.width i = some a)
    (right : operand s op.input.width j = some b) :
    (op.instruction i j).eval s = some (op.eval a b) := by
  cases op with
  | bits _ dir => cases dir <;> exact left
  | neg => exact congrArg (Option.map _) left
  | binary => exact (FP.binary_iff ..).mpr ⟨of_decide_eq_true valid,_,_,left,right,rfl⟩
  | math => exact (FP.math_iff ..).mpr ⟨of_decide_eq_true valid,_,left,rfl⟩
  | fromInt | toInt => exact Option.bind_eq_some_iff.mpr ⟨_,left,rfl⟩
  | convert f g =>
    have ne : f ≠ g := of_decide_eq_true valid
    refine Option.bind_eq_some_iff.mpr ⟨(),ite_eq_left ne,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,left,rfl⟩

theorem Real.choice (op : Real) (i j a b) :
    (op.instruction i j).Choice a b ↔ op.Allows a b := by
  cases op <;> rfl

theorem Real.typed {op : Real} (ok : (op.instruction i j).eval s = some a)
    (allowed : op.Allows a b) : op.output.Fits (.word b) := by
  have size := FP.Op.choice_width ok ((op.choice ..).mpr allowed)
  have scalar : op.output.scalar = true := by
    cases op with
    | bits _ dir => cases dir <;> rfl
    | binary => simp only [output]; split <;> rfl
    | _ => rfl
  have eq : op.output.width = (op.instruction i j).width := by
    cases op with
    | bits _ dir => cases dir <;> rfl
    | binary => simp only [output,instruction,FP.Op.width]; split <;> rfl
    | _ => rfl
  exact (Ty.scalar_iff scalar).mpr ⟨rfl,eq.symm ▸ size⟩

theorem Lane.choice (op : Lane) (t : Simd) (i j k v u) :
    t.Choice (op.instruction i j k) v u ↔ op.Allows t v u := by
  constructor
  · intro h
    cases h with
    | same => exact .exact
    | binary kind range pairs =>
      cases op <;> cases kind
      exact .arithmetic rfl range pairs
    | sum kind many result =>
      cases op <;> cases kind
      exact .sum rfl many result
  · intro h
    cases h with
    | exact => exact .same
    | arithmetic kind range pairs =>
      cases kind
      exact .binary rfl range pairs
    | sum kind many result =>
      cases kind
      exact .sum rfl many result

theorem Lane.typed {op : Lane} {t : Simd}
    (ok : t.eval s (op.instruction i j k) = some v) (allowed : op.Allows t v u) :
    (op.output t).Fits u := by
  have result := Simd.Choice.typed ok ((op.choice ..).mpr allowed)
  cases op with
  | binary tag =>
    simp only [instruction,Simd.Result,output] at result ⊢
    split at result
    · next cmp =>
      rw [ite_eq_left cmp]
      obtain ⟨xs,rfl,good⟩ := result
      refine ⟨sliceWord xs,?_,?_⟩
      · rw [← good.1]; rfl
      · rw [← good.1,Safety.tabulate,good.1]
        exact good
    · next plain => rw [ite_eq_right plain]; exact result
  | _ => exact result

private theorem vector_read {t : Simd} (read : s.frame.get (.reg i) = some a)
    (good : Ty.Fits a (.vector t)) : t.read s (.reg i) = some (elements a) := by
  obtain ⟨xs,rfl,words⟩ := good
  exact Simd.read_iff.mpr ⟨read,words⟩

theorem Lane.agrees {op : Lane} {s : State} {t : Simd} (valid : op.valid t = true)
    (aRead : s.frame.get (.reg i) = some a) (aTy : (op.inputs t).1.Fits a)
    (bRead : s.frame.get (.reg j) = some b) (bTy : (op.inputs t).2.1.Fits b)
    (cRead : s.frame.get (.reg k) = some c) (cTy : (op.inputs t).2.2.Fits c) :
    t.eval s (op.instruction i j k) = some (op.eval t a b c) := by
  cases op with
  | splat =>
    obtain ⟨v,rfl,small⟩ := aTy
    have get : word s i = some v := by rw [word,aRead]; rfl
    exact Simd.splat_iff.mpr ⟨valid,_,operand_iff.mpr ⟨get,small⟩,rfl⟩
  | fromArray =>
    obtain ⟨fn,rfl,words⟩ := aTy
    exact Simd.fromArray_iff.mpr ⟨valid,fn,aRead,words,rfl⟩
  | binary tag =>
    exact Simd.binary_iff.mpr ⟨valid,_,_,vector_read aRead aTy,vector_read bRead bTy,rfl⟩
  | select =>
    obtain ⟨fn,rfl,words⟩ := aTy
    have mask : Simd.readMask t.count s i = some ((List.range t.count).map fn) :=
      Simd.readMask_iff.mpr ⟨⟨_,aRead,ite_eq_left rfl⟩,words⟩
    exact Simd.select_iff.mpr ⟨valid,_,_,_,mask,vector_read bRead bTy,vector_read cRead cTy,rfl⟩
  | reduce =>
    obtain ⟨xs,rfl,shape⟩ := aTy
    cases xs with
    | nil =>
      have pos := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).1
      exact False.elim (Nat.ne_of_lt pos shape.1)
    | cons h tail =>
      exact Simd.reduce_iff.mpr ⟨valid,h,tail,Simd.read_iff.mpr ⟨aRead,shape⟩,rfl⟩

theorem shift_safe (ok : shift op b = true) (x : Env) (a : Nat) :
    ∃ t k v, op = Scalar.Op.checked t k ∧
      Scalar.arithmetic t k a (number (b.read x)) = .ok v := by
  cases op with
  | checked t k =>
    cases k <;> cases b <;> try contradiction
    all_goals exact ⟨_,_,_,rfl,ite_eq_left (of_decide_eq_true ok).2.2⟩
  | _ => contradiction

-- Use the checked scalar operation theorem, with both operands read
-- from the current environment. No compiler proof annotation is assumed.
theorem int_step {op : Scalar.Op} (left : operand s op.input.width i = some a)
    (right : operand s op.input.width j = some b) (p : Code) (w : World)
    (act : ins.action = op.action d i j false) :
    execute p w.mode s w.memory ins =
      match op.run a b with
      | .error e => finish s w.memory (.trap e ins.origin)
      | .ok r => .tick (.run (BIR.Generic.write s d r)) w.memory := by
  let x : Scalar.Inputs := fun _ => 0
  let v : Nat → Scalar.Value := fun n => .lit op.input n
  obtain ⟨l,ha⟩ := operand_iff.mp left
  obtain ⟨r,hb⟩ := operand_iff.mp right
  have ea : (v a).eval x = a := Nat.mod_eq_of_lt ha
  have eb : (v b).eval x = b := Nat.mod_eq_of_lt hb
  have h := Source.Control.operation (op := op) (a := v a) (b := v b) (x := x) (facts := [])
    (fun _ _ h => nomatch h) (.inl rfl) (ea.symm ▸ l) (eb.symm ▸ r) rfl rfl p w act
  rw [ea,eb] at h
  cases run : op.run a b with
  | error => rw [run] at h; exact h
  | ok z =>
    have eq : (Scalar.Value.app op (v a) (v b)).eval x = z := by
      rw [Scalar.Value.eval,ea,eb,run]
      exact Nat.mod_eq_of_lt (op.small ha run)
    rw [run,eq] at h
    exact h

end Oath.Source.Numeric
