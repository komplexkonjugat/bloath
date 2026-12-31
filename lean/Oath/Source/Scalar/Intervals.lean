import Oath.Source.Scalar.Order
import Oath.Source.Scalar.Sharing

namespace Oath.Source.Scalar
open BIR.Generic (Integer Arithmetic)
open BIR.Generic.Safety (Interval full full_mem predict predict_sound castRange cast_sound mask_le)
set_option backward.match.sparseCases false

abbrev Facts := List (Value × Bool)
def Holds (x : Inputs) (facts : Facts) := ∀ v b, (v,b) ∈ facts → v.eval x = b.toNat

theorem arithmetic_agrees (t op a b) :
    arithmetic t op a b = BIR.Generic.calculate t op a b := by cases op <;> rfl

namespace Intervals
abbrev Edges := List (OrderFact Value)
def Valid (x : Inputs) (es : Edges) := ∀ e ∈ es, e.TrueAt (Value.eval x)

def edge : Value × Bool → Option (OrderFact Value)
  | (.app (.binary t op) a b,taken) =>
    if t.signed then none else OrderFact.orient a b op taken
  | _ => none

theorem valid (h : Holds x fs) : Valid x (fs.filterMap edge) := by
  intro e mem
  obtain ⟨⟨v,taken⟩,member,hit⟩ := List.mem_filterMap.mp mem
  have ev := h v taken member
  simp only [edge] at hit
  split at hit <;> try contradiction
  next t op a b _ eq =>
    cases eq
    split at hit <;> try contradiction
    next sign =>
      refine OrderFact.orient_sound (Bool.eq_false_iff.mpr sign) ?_ hit
      have cmp : op.comparison = true := by
        cases op <;> cases taken <;> first | rfl | contradiction
      have small : op.apply t (a.eval x) (b.eval x) < 2 := by
        have bit (b : Bool) : b.toNat < 2 := by cases b <;> decide
        cases op <;> first | exact bit _ | contradiction
      simpa only [Value.eval,Op.run,Except.toOption,Option.getD_some,Op.output,cmp,ite_true,
        TypeOf.width,Nat.mod_eq_of_lt small] using ev

-- A bound for an arbitrary term is always available, even if an earlier
-- checked expression would trap. In particular use the *encoded* literal.
def basic (v : Value) : Interval :=
  match v with
  | .lit t n => let k := n % 2^t.width; ⟨k,k⟩
  | _ => ⟨0,2^v.ty.width-1⟩

theorem basic_sound (v : Value) (x) : (basic v).Mem (v.eval x) := by
  cases v
  case lit => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  all_goals exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt (Value.bound _ _)⟩

def refine (es : Edges) (v : Value) (i : Interval) :=
  es.foldl (OrderFact.narrow v basic) i

theorem refine_sound (h : Valid x es) (m : i.Mem (v.eval x)) :
    (refine es v i).Mem (v.eval x) := by
  induction es generalizing i with
  | nil => exact m
  | cons e es ih =>
    exact ih (fun f mem => h f (List.mem_cons_of_mem _ mem))
      (OrderFact.narrow_sound (h e List.mem_cons_self) (basic_sound ..) (basic_sound ..) m)

-- Follow only decreasing operations. For AND either input is an upper
-- bound. A right shift is decreasing only on the unsigned interpretation.
def below (upper : List Value) : Value → Bool
  | .app op a b => decide (.app op a b ∈ upper) ||
      match op with
      | .binary _ .land => below upper a || below upper b
      | .checked t .shr => !t.signed && below upper a
      | _ => false
  | v => decide (v ∈ upper)

def belowShared (upper : List Value) := Value.shared (below upper)
  (fun op a b l r => decide (Value.app op a b ∈ upper) ||
    match op with
    | .binary _ .land => l || r
    | .checked t .shr => !t.signed && l
    | _ => false) (fun _ _ _ => rfl)

@[csimp] theorem below_shared : below = belowShared := by
  funext upper
  exact Value.shared_eq ..

theorem below_sound (h : ∀ a ∈ upper, a.eval x ≤ n) (ok : below upper v = true) :
    v.eval x ≤ n := by
  induction v with
  | arg | lit => exact h _ (of_decide_eq_true ok)
  | app op a b ih jh =>
    rw [below.eq_def] at ok
    dsimp only at ok
    rcases Bool.or_eq_true_iff.mp ok with yes|yes
    · exact h _ (of_decide_eq_true yes)
    apply Nat.le_trans (Nat.mod_le ..)
    cases op with
    | binary t k =>
      cases k <;> try contradiction
      have le := mask_le t.bits (a.eval x) (b.eval x)
      rcases Bool.or_eq_true_iff.mp yes with l|r
      · exact Nat.le_trans le.1 (ih l)
      · exact Nat.le_trans le.2 (jh r)
    | checked t k =>
      cases k <;> try contradiction
      obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp yes
      simp only [Op.run]
      cases run : arithmetic t .shr (a.eval x) (b.eval x) with
      | error => exact Nat.zero_le _
      | ok => exact Nat.le_trans (shr_le ((Bool.not_eq_true' _).mp u) run) (ih l)
    | _ => contradiction

def ordered (es : Edges) (a b : Value) :=
  below (OrderFact.predecessors es es.length [a]) b

theorem ordered_sound (h : Valid x es) (ok : ordered es a b = true) :
    b.eval x ≤ a.eval x := by
  refine below_sound (OrderFact.predecessors_sound h _ ?_) ok
  intro v mem
  cases List.mem_singleton.mp mem
  exact Nat.le_refl _

def estimate (es : Edges) (t : Integer) (k : Arithmetic) (a b : Value) (i j : Interval) :=
  if 0 < t.bits ∧ a.ty = .number t then
    predict t k i j (decide (k = .sub) && ordered es a b)
  else none

theorem estimate_sound (h : Valid x es) (l : i.Mem (a.eval x)) (r : j.Mem (b.eval x))
    (ok : estimate es t k a b i j = some e) :
    ∃ n, arithmetic t k (a.eval x) (b.eval x) = .ok n ∧ e.range.Mem n := by
  unfold estimate at ok
  split at ok <;> try contradiction
  next pair =>
    have ha := a.bound x
    rw [pair.2] at ha
    obtain ⟨n,run,good⟩ := predict_sound (t := t) pair.1 l r ha
      (fun p => ordered_sound h (Bool.and_eq_true_iff.mp p).2) ok
    exact ⟨n,by rw [arithmetic_agrees,run],good.1⟩

def result (es : Edges) (op : Op) (a b : Value) (i j : Interval) : Interval :=
  match op with
  | .binary _ .land => ⟨0,min i.hi j.hi⟩
  | .cast t u => if a.ty = .number t then castRange t u i else full u
  | .checked t k => ((estimate es t k a b i j).map (·.range)).getD (full t)
  | _ => basic (.app op a b)

theorem result_sound (h : Valid x es) (l : i.Mem (a.eval x)) (r : j.Mem (b.eval x)) (op) :
    (result es op a b i j).Mem ((Value.app op a b).eval x) := by
  unfold result
  split
  · next t =>
    have m := mask_le t.bits (a.eval x) (b.eval x)
    exact ⟨Nat.zero_le _,Nat.le_trans (Nat.mod_le ..)
      (Nat.le_min.mpr ⟨Nat.le_trans m.1 l.2,Nat.le_trans m.2 r.2⟩)⟩
  · next t u =>
    split
    · next ty =>
      have ha := a.bound x
      rw [ty] at ha
      change (castRange t u i).Mem (u.encode (t.value (a.eval x)) % u.modulus)
      rw [Nat.mod_eq_of_lt (u.encode_range _)]
      exact cast_sound l ha u
    · exact full_mem (Value.bound _ _)
  · next t k =>
    cases eq : estimate es t k a b i j with
    | none => exact full_mem (Value.bound _ _)
    | some e =>
      obtain ⟨n,run,mem⟩ := estimate_sound h l r eq
      have small := BIR.Generic.calculate_range ((arithmetic_agrees ..).symm.trans run)
      rw [Value.eval,Op.run,run]
      change e.range.Mem (n % t.modulus)
      rw [Nat.mod_eq_of_lt small]
      exact mem
  · exact basic_sound ..

def interval (es : Edges) : Value → Interval
  | .app op a b => refine es (.app op a b) (result es op a b (interval es a) (interval es b))
  | v => refine es v (basic v)

def intervalShared (es : Edges) := Value.shared (interval es)
  (fun op a b i j => refine es (.app op a b) (result es op a b i j)) (fun _ _ _ => rfl)

@[csimp] theorem interval_shared : interval = intervalShared := by
  funext es
  exact Value.shared_eq ..

theorem interval_sound (h : Valid x es) (v) : (interval es v).Mem (v.eval x) := by
  induction v with
  | app op a b ih jh => exact refine_sound h (result_sound h ih jh op)
  | _ => exact refine_sound h (basic_sound ..)

def allows (fs : Facts) (a b : Value) : Op → Bool
  | .checked t k =>
    let es := fs.filterMap edge
    !t.signed && (estimate es t k a b (interval es a) (interval es b)).isSome
  | _ => false

theorem allows_sound (h : Holds x fs) (ok : allows fs a b op = true) :
    ∃ n, op.run (a.eval x) (b.eval x) = .ok n := by
  cases op <;> try contradiction
  obtain ⟨_,est⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
  have good := valid h
  obtain ⟨n,run,_⟩ := estimate_sound good (interval_sound good _) (interval_sound good _) est
  exact ⟨n,run⟩

end Intervals
end Oath.Source.Scalar
