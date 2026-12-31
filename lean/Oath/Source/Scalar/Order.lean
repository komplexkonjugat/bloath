import Oath.Source.Scalar.Values
import Oath.BIR.Generic.SafetyBinary

/- Path-sensitive inequalities on immutable source terms. Keep the two
   value languages separate: each supplies its own evaluation and proves
   which comparisons hold on the current edge. -/
namespace Oath.Source.Scalar
open BIR.Generic (Integer)
open BIR.Generic.Safety (Interval)
set_option backward.match.sparseCases false

structure OrderFact (α : Type) where
  lower : α
  upper : α
  gap : Nat

namespace OrderFact
variable {α : Type} {eval : α → Nat} {e : OrderFact α}

def TrueAt (eval : α → Nat) (e : OrderFact α) :=
  eval e.lower + e.gap ≤ eval e.upper

def orient (a b : α) : Pure → Bool → Option (OrderFact α)
  | .lt,true | .ge,false => some ⟨a,b,1⟩
  | .gt,true | .le,false => some ⟨b,a,1⟩
  | .le,true | .gt,false => some ⟨a,b,0⟩
  | .ge,true | .lt,false => some ⟨b,a,0⟩
  | _,_ => none

theorem orient_sound {t : Integer} (unsigned : t.signed = false)
    (test : op.apply t (eval a) (eval b) = taken.toNat)
    (hit : orient a b op taken = some e) : TrueAt eval e := by
  cases op <;> cases taken <;> cases hit
  all_goals
    simp [Pure.apply,Integer.value,unsigned] at test
    exact test

variable [DecidableEq α]

-- An upper bound propagates backwards over the comparison edges.
-- One pass per edge suffices even for comparisons encountered in
-- reverse order. Stop when no new term was reached.
def extend (seen : List α) (es : List (OrderFact α)) : List α :=
  es.filterMap fun f =>
    if f.upper ∈ seen ∧ f.lower ∉ seen then some f.lower else none

def predecessors (es : List (OrderFact α)) : Nat → List α → List α
  | 0,seen => seen
  | n+1,seen =>
    let more := extend seen es
    if more.isEmpty then seen else predecessors es n (more ++ seen)

theorem predecessors_sound (valid : ∀ f ∈ es, TrueAt eval f) (n : Nat)
    (known : ∀ a ∈ seen, eval a ≤ y) :
    ∀ a ∈ predecessors es n seen, eval a ≤ y := by
  induction n generalizing seen with
  | zero => exact known
  | succ n ih =>
    simp only [predecessors]
    split
    · exact known
    · apply ih
      intro a mem
      rcases List.mem_append.mp mem with new|old
      · obtain ⟨f,member,hit⟩ := List.mem_filterMap.mp new
        split at hit <;> try contradiction
        next pair =>
          cases hit
          exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (valid f member))
            (known _ pair.1)
      · exact known _ old

def narrow (v : α) (bound : α → Interval) (i : Interval) (e : OrderFact α) : Interval :=
  if v = e.lower then ⟨i.lo,min i.hi ((bound e.upper).hi - e.gap)⟩
  else if v = e.upper then ⟨max i.lo ((bound e.lower).lo + e.gap),i.hi⟩
  else i

theorem narrow_sound (ok : TrueAt eval e) (l : (bound e.lower).Mem (eval e.lower))
    (r : (bound e.upper).Mem (eval e.upper)) (mem : i.Mem (eval v)) :
    (narrow v bound i e).Mem (eval v) := by
  unfold narrow
  split
  · next eq =>
    subst v
    exact ⟨mem.1,Nat.le_min.mpr ⟨mem.2,Nat.le_sub_of_add_le (Nat.le_trans ok r.2)⟩⟩
  · split
    · next eq =>
      subst v
      exact ⟨Nat.max_le.mpr ⟨mem.1,Nat.le_trans (Nat.add_le_add_right l.1 _) ok⟩,mem.2⟩
    · exact mem

end OrderFact

-- The two operations below can lose high bits, but can never increase
-- the unsigned word. The count is only exponentiated on a valid shift.
theorem shr_le {t : Integer} (u : t.signed = false)
    (run : arithmetic t .shr a b = .ok n) : n ≤ a := by
  simp only [arithmetic,Integer.value,u,Bool.false_and,Bool.false_eq_true,ite_false] at run
  split at run <;> try contradiction
  cases run
  rw [show (2 : Int)^b = ↑(2^b : Nat) from rfl,← Int.natCast_ediv,Integer.encode_nat]
  have pos := Nat.two_pow_pos b
  exact Nat.le_trans (Nat.mod_le ..) (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ pos))))

end Oath.Source.Scalar
