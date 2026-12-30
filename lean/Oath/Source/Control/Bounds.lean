import Oath.Source.Control.Frames

/- A NoWrap row in the original link is an obligation. For an unsigned
   successor the strict upper comparison supplies room for one more.
   The failed base case of recursion can justify several subtractions. -/
namespace Oath.Source.Control
open Scalar (Value TypeOf Inputs Op Facts Holds Pure)
open BIR.Generic
set_option backward.match.sparseCases false

def smaller (a b : Value) : Bool :=
  if a = b then true else
  match a,b with
  | .lit t m,.lit u n => decide (m % 2^t.width ≤ n % 2^u.width)
  | _,_ => false

def reason (t : Integer) (sub : Bool) (a b : Value) : Value × Bool → Bool
  | (.app (.binary u .lt) l r,test) =>
    decide (u = t ∧ l = a ∧ r.ty = .number t) &&
      (if sub then !test && smaller b r else test && decide (b = .lit (.number t) 1))
  | (.app (.binary u .ge) l r,true) =>
    sub && decide (u = t ∧ l = a) && smaller b r
  | _ => false

def smallCount (bits : Nat) : Value → Bool
  | .lit t n => decide (n % 2^t.width < bits)
  | .arg .. | .app .. => false

theorem count_sound {bits : Nat} (ok : smallCount bits v = true) (x) : v.eval x < bits := by
  cases v with
  | lit => exact of_decide_eq_true ok
  | _ => contradiction

def inferred (facts : Facts) (a b : Value) (op : Op) : Bool :=
  Scalar.justified facts b op ||
    match op with
    | .checked t .add => !t.signed && facts.any (reason t false a b)
    | .checked t .sub => !t.signed && facts.any (reason t true a b)
    | .checked t .shl | .checked t .shr => smallCount t.bits b
    | _ => false

theorem smaller_sound (le : smaller a b = true) (x) : a.eval x ≤ b.eval x := by
  unfold smaller at le
  split at le
  · next e => rw [e]; exact Nat.le_refl _
  · cases a <;> cases b <;> try contradiction
    exact of_decide_eq_true le

private theorem compare_lt (u : t.signed = false) (x a b) :
    (Value.app (.binary t .lt) a b).eval x = (decide (a.eval x < b.eval x)).toNat := by
  simp [Value.eval,Op.run,Pure.apply,TypeOf.width,Op.output,Pure.comparison,Integer.value,u,
    Except.toOption]
  cases decide (a.eval x < b.eval x) <;> decide

private theorem compare_ge (u : t.signed = false) (x a b) :
    (Value.app (.binary t .ge) a b).eval x = (decide (b.eval x ≤ a.eval x)).toNat := by
  simp [Value.eval,Op.run,Pure.apply,TypeOf.width,Op.output,Pure.comparison,Integer.value,u,
    Except.toOption]
  cases decide (b.eval x ≤ a.eval x) <;> decide

theorem room (h : Holds x facts) (u : t.signed = false)
    (why : facts.any (reason t false a b) = true) : a.eval x + b.eval x < t.modulus := by
  obtain ⟨⟨v,k⟩,mem,ok⟩ := List.any_eq_true.mp why
  have eq := h v k mem
  simp only [reason] at ok
  split at ok <;> try contradiction
  next l r test pair =>
    cases pair
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,ite_false] at ok
    obtain ⟨⟨rfl,rfl,ty⟩,rfl,rfl⟩ := ok
    rw [compare_lt u] at eq
    have lt : l.eval x < r.eval x := by simpa using eq
    have bound := r.bound x
    rw [ty] at bound
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (Nat.mod_le 1 _)) (Nat.lt_of_le_of_lt lt bound)

theorem decrease (h : Holds x facts) (u : t.signed = false)
    (why : facts.any (reason t true a b) = true) : b.eval x ≤ a.eval x := by
  obtain ⟨⟨v,k⟩,mem,ok⟩ := List.any_eq_true.mp why
  have eq := h v k mem
  simp only [reason] at ok
  split at ok <;> try contradiction
  · rename_i pair
    cases pair
    simp only [Bool.and_eq_true,decide_eq_true_eq,ite_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨rfl,rfl,_⟩,rfl,le⟩ := ok
    rw [compare_lt u] at eq
    exact Nat.le_trans (smaller_sound le x) (Nat.le_of_not_lt (by simpa using eq))
  · rename_i pair
    cases pair
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,rfl,rfl⟩,le⟩ := ok
    rw [compare_ge u] at eq
    exact Nat.le_trans (smaller_sound le x) (by simpa using eq)

theorem inferred_safe (h : Holds x facts) (ta : a.ty = op.input)
    (ok : inferred facts a b op = true) : ∃ v, op.run (a.eval x) (b.eval x) = .ok v := by
  rcases Bool.or_eq_true_iff.mp ok with old|why
  · exact Scalar.justified_sound h old _
  cases op with
  | checked t k =>
    cases k <;> try contradiction
    case shl => simp [Op.run,Scalar.arithmetic,count_sound why x]
    case shr => simp [Op.run,Scalar.arithmetic,count_sound why x]
    all_goals
      obtain ⟨notSigned,proof⟩ := Bool.and_eq_true_iff.mp why
      have u := (Bool.not_eq_true' _).mp notSigned
    · have lt := room h u proof
      have fit : t.fits (t.value (a.eval x) + t.value (b.eval x)) = true := by
        rw [Integer.fits_iff]
        simp only [Integer.value,u,Bool.false_and,Bool.false_eq_true,ite_false,← Int.natCast_add]
        exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr lt⟩
      simp [Op.run,Scalar.arithmetic,fit]
    · have le := decrease h u proof
      have ha := a.bound x
      rw [ta] at ha
      have fit : t.fits (t.value (a.eval x) - t.value (b.eval x)) = true := by
        rw [Integer.fits_iff]
        simp only [Integer.value,u,Bool.false_and,Bool.false_eq_true,ite_false,← Int.ofNat_sub le]
        exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt (Nat.sub_le ..) ha)⟩
      simp [Op.run,Scalar.arithmetic,fit]
  | _ => contradiction

theorem operation {op : Op} {a b : Value} (h : Holds x facts)
    (just : inf = false ∨ inferred facts a b op = true)
    (left : word s r = some (a.eval x)) (right : word s q = some (b.eval x))
    (ta : a.ty = op.input) (tb : b.ty = op.input) (p : Code) (w : World)
    (row : i.action = op.action d r q inf) :
    execute p w.mode s w.memory i =
      match op.run (a.eval x) (b.eval x) with
      | .error e => finish s w.memory (.trap e i.origin)
      | .ok _ => .tick (.run (BIR.Generic.write s d ((Value.app op a b).eval x))) w.memory := by
  rcases just with off|ok
  · exact op.step h (.inl off) left right ta tb p w row
  obtain ⟨v,run⟩ := inferred_safe h ta ok
  have ha := a.bound x
  have hb := b.bound x
  rw [ta] at ha
  rw [tb] at hb
  have same : (Value.app op a b).eval x = v := by
    rw [Value.eval,run]; exact Nat.mod_eq_of_lt (op.small ha run)
  rw [run,same]
  cases op with
  | checked t k =>
    simp only [Op.run,Scalar.arithmetic_agrees] at run
    have pass := arithmetic_success left right ha hb run w.memory d i.origin
    cases inf <;> simp only [execute,row,Op.action,ite_true,Bool.false_eq_true,ite_false,
      pass.2.2.1,pass.2.2.2]
  | _ => contradiction

end Oath.Source.Control
