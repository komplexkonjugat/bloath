import Oath.Source.Scalar.Validate
import Oath.BIR.Generic.Wide

namespace Oath.Source.Scalar
open Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Pure.agrees (op : Pure) {t : Integer} (ha : a < t.modulus) (hb : b < t.modulus) :
    plain t op.tag a b = some (op.apply t a b) := by
  cases op <;> simp [plain,guard,ha,hb,tag,apply]

private theorem Pure.small (op : Pure) (t : Integer) (a b) :
    op.apply t a b < 2^(Op.binary t op).output.width := by
  have bit (b : Bool) : b.toNat < 2^TypeOf.boolean.width := by cases b <;> decide
  cases op <;> first | exact t.encode_range _ | exact bits_range .. | exact bit _

theorem Op.small {op : Op} (ha : a < 2^op.input.width) (ok : op.run a b = .ok r) :
    r < 2^op.output.width := by
  cases op with
  | checked t k =>
    change arithmetic _ _ _ _ = _ at ok
    rw [arithmetic_agrees] at ok
    exact calculate_range ok
  | binary t k => cases ok; exact k.small t a b
  | cast t u => cases ok; exact u.encode_range _
  | complement ty => cases ok; exact (BIR.Generic.complement ha).1

theorem remembers (h : Holds x facts) (eq : v.eval x = b.toNat) :
    Holds x ((v,b)::facts) := by
  intro a c mem
  rcases List.mem_cons.mp mem with e|tail
  · cases e; exact eq
  · exact h a c tail

theorem nonzero_sound (h : Holds x facts) (ok : nonzero facts t v = true) : v.eval x ≠ 0 := by
  intro zero
  unfold nonzero at ok
  rcases of_decide_eq_true ok with e|e|e
  all_goals
    have bad := h _ _ e
    simp [Value.eval,zero,Op.run,Pure.apply,Op.output,Pure.comparison,TypeOf.width,Except.toOption] at bad

theorem justified_sound (h : Holds x facts) (ok : justified facts b op = true) (a : Nat) :
    ∃ r, op.run a (b.eval x) = .ok r := by
  cases op with
  | checked t k =>
    cases k <;> try contradiction
    all_goals
      obtain ⟨neg,nz⟩ := Bool.and_eq_true_iff.mp ok
      have uns := (Bool.not_eq_true' _).mp neg
      simp [Op.run,arithmetic,nonzero_sound h nz,uns]
  | _ => contradiction

theorem guarded_sound (h : Holds x fs) (ok : guarded fs a b op = true) :
    ∃ n, op.run (a.eval x) (b.eval x) = .ok n := by
  rcases Bool.or_eq_true_iff.mp ok with p|p
  · exact justified_sound h p _
  · exact Intervals.allows_sound h p

theorem Op.ordinary (op : Op) (d x y inf) :
    (op.action d x y inf).floating = false := by cases op <;> rfl

-- Match a complete instruction. A successful result becomes the exact
-- word in the next frame. An error is a terminal packet at this site.
theorem Op.step {op : Op} {a b : Value} {input : Inputs} (h : Holds input facts)
    (just : inf = false ∨ justified facts b op = true)
    (left : word s x = some (a.eval input)) (right : word s y = some (b.eval input))
    (ta : a.ty = op.input) (tb : b.ty = op.input) (p : Code) (w : World)
    (row : i.action = op.action d x y inf) :
    execute p w.mode s w.memory i =
      match op.run (a.eval input) (b.eval input) with
      | .error e => finish s w.memory (.trap e i.origin)
      | .ok _ => .tick (.run (write s d ((Value.app op a b).eval input))) w.memory := by
  have ha := a.bound input
  have hb := b.bound input
  rw [ta] at ha
  rw [tb] at hb
  cases run : op.run (a.eval input) (b.eval input) with
  | error e =>
    have clear : inf = false := by
      rcases just with off|yes
      · exact off
      obtain ⟨_,good⟩ := justified_sound h yes (a.eval input)
      rw [good] at run; contradiction
    subst inf
    cases op with
    | checked t k =>
      simp only [Op.run,arithmetic_agrees] at run
      have err := (arithmetic_failure left right ha hb run w.memory d i.origin).2.1
      simp only [execute,row,action,Bool.false_eq_true,ite_false,err]
    | _ => contradiction
  | ok r =>
    have same : (Value.app op a b).eval input = r := by
      rw [Value.eval,run]
      exact Nat.mod_eq_of_lt (op.small ha run)
    rw [same]
    cases op with
    | checked t k =>
      simp only [Op.run,arithmetic_agrees] at run
      have ok := arithmetic_success left right ha hb run w.memory d i.origin
      cases inf <;> simp only [execute,row,action,ite_true,Bool.false_eq_true,ite_false,
        ok.2.2.1,ok.2.2.2]
    | binary t k =>
      cases run
      have pass := k.agrees (t := t) ha hb
      simp [execute,row,action,left,right,pass]
    | cast t u =>
      cases run
      have read := operand_iff.mpr ⟨left,ha⟩
      simp only [execute,row,action,read,Op.input,TypeOf.width] at *
    | complement ty =>
      cases run
      have read := operand_iff.mpr ⟨left,ha⟩
      simp only [execute,row,action,read,Op.input] at *

theorem Op.guarded_step {op : Op} {a b : Value} {input : Inputs} (h : Holds input facts)
    (just : inf = false ∨ guarded facts a b op = true)
    (left : word s x = some (a.eval input)) (right : word s y = some (b.eval input))
    (ta : a.ty = op.input) (tb : b.ty = op.input) (p : Code) (w : World)
    (row : i.action = op.action d x y inf) :
    execute p w.mode s w.memory i =
      match op.run (a.eval input) (b.eval input) with
      | .error e => finish s w.memory (.trap e i.origin)
      | .ok _ => .tick (.run (write s d ((Value.app op a b).eval input))) w.memory := by
  rcases just with off|ok
  · exact op.step h (.inl off) left right ta tb p w row
  obtain ⟨v,run⟩ := guarded_sound h ok
  have ha := a.bound input
  have hb := b.bound input
  rw [ta] at ha
  rw [tb] at hb
  have same : (Value.app op a b).eval input = v := by
    rw [Value.eval,run]; exact Nat.mod_eq_of_lt (op.small ha run)
  rw [run,same]
  cases op with
  | checked t k =>
    simp only [Op.run,arithmetic_agrees] at run
    have pass := arithmetic_success left right ha hb run w.memory d i.origin
    cases inf <;> simp only [execute,row,action,ite_true,Bool.false_eq_true,ite_false,
      pass.2.2.1,pass.2.2.2]
  | _ => contradiction

end Oath.Source.Scalar
