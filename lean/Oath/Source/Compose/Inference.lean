import Oath.Source.Compose.Bounds

namespace Oath.Source.Compose.Bounds
open Aggregate
open BIR.Generic (Integer Datum Arithmetic)
open BIR.Generic.Safety (Interval limit positive_value positive_exact limit_le castRange cast_sound)
set_option backward.match.sparseCases false

variable {x : Inputs} {fs : Ledger} {a b : Value} {t : Integer}

-- A successful checked increment also establishes a fact on its
-- fallthrough. Never use that fact to justify the increment itself.
def record (fs : Ledger) (op : Op) (vs : List Value) : Ledger :=
  let v := apply op vs
  match op,vs with
  | .read s,[a,i] => .access s a i :: fs
  | .calc (.cast t u),[a,_] => .range v (castRange t u (interval fs t a)) :: fs
  | .calc (.binary t .land),[a,b] =>
    .range v ⟨0,min (interval fs t a).hi (interval fs t b).hi⟩ :: fs
  | .calc (.checked t k),[a,b] =>
    match estimate fs t k a b with
    | some e => .range v e.range :: fs
    | none =>
      let i := interval fs t a
      let j := interval fs t b
      if k = .add ∧ i.hi < limit t ∧ j.hi < limit t then
        .range v ⟨i.lo + j.lo,limit t - 1⟩ :: fs
      else fs
  | _,_ => fs

theorem sum_range (h : Sound x fs) (u : a.eval x = .word j) (l : j < t.modulus)
    (v : b.eval x = .word k) (r : k < t.modulus)
    (left : (interval fs t a).hi < limit t) (right : (interval fs t b).hi < limit t)
    (run : Scalar.arithmetic t .add j k = .ok n) :
    (Interval.mk ((interval fs t a).lo + (interval fs t b).lo) (limit t-1)).Mem n := by
  have p := interval_sound h u l
  have q := interval_sound h v r
  simp only [Scalar.arithmetic,positive_value (Nat.lt_of_le_of_lt p.2 left),
    positive_value (Nat.lt_of_le_of_lt q.2 right),← Int.natCast_add] at run
  split at run <;> try contradiction
  next fit =>
    cases run
    have small : j+k < limit t := by
      rw [Integer.fits_iff] at fit
      unfold limit
      split at fit <;> rename_i sign <;> simp only [sign,ite_true] <;> exact Int.ofNat_lt.mp fit.2
    rw [Integer.encode_nat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (limit_le t))]
    exact ⟨Nat.add_le_add p.1 q.1,Nat.le_sub_one_of_lt small⟩

theorem record_sound (h : Sound x fs) {op : Op}
    (run : op.run (vs.map (Value.eval x)) = some (.ok out)) : Sound x (record fs op vs) := by
  unfold record
  dsimp only
  split
  · next s a i =>
    apply h.push
    intro n j len ix
    obtain ⟨_,read,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,value,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj (len.symm.trans read)
    cases Option.some.inj (ix.symm.trans value)
    exact Nat.lt_of_not_ge (by intro le; simp [le] at done)
  · next t u a b =>
    apply h.push
    intro n ev
    obtain ⟨_,_,p,l,_,_,ok⟩ := operands (op := .cast t u) (a := a) (b := b) ev
    cases ok
    exact cast_sound (interval_sound h p l) l u
  · next t a b =>
    apply h.push
    intro n ev
    obtain ⟨j,k,p,l,q,r,ok⟩ := operands (op := .binary t .land) (a := a) (b := b) ev
    cases ok
    have m := BIR.Generic.Safety.mask_le t.bits j k
    exact ⟨Nat.zero_le _,Nat.le_min.mpr ⟨Nat.le_trans m.1 (interval_sound (t := t) h p l).2,
      Nat.le_trans m.2 (interval_sound (t := t) h q r).2⟩⟩
  · next t k a b =>
    split
    · next e est =>
      apply h.push
      intro n ev
      obtain ⟨_,_,p,l,q,r,ok⟩ := operands (op := .checked t k) (a := a) (b := b) ev
      obtain ⟨_,eq,mem⟩ := estimate_sound h p l q r est
      cases Except.ok.inj (ok.symm.trans eq)
      exact mem
    · split
      · next good =>
        obtain ⟨rfl,left,right⟩ := good
        apply h.push
        intro n ev
        obtain ⟨_,_,p,l,q,r,ok⟩ := operands (op := .checked t .add) (a := a) (b := b) ev
        exact sum_range h p l q r left right ok
      · exact h
  · exact h

-- Intervals alone forget the correlation between the low endpoint
-- and the difference. Recover it from the exact successful operations.
def midpoint (t : Integer) (a b : Value) : Bool :=
  match b with
  | .app (.calc (.checked u .div)) (.cons
      (.app (.calc (.checked v .sub)) (.cons _ (.cons lo .nil))) (.cons (.word d) .nil)) =>
    decide (u = t ∧ v = t ∧ lo = a ∧ t.signed = false ∧ 0 < t.bits ∧ 0 < d)
  | _ => false

theorem midpoint_sound (ok : midpoint t a b = true) (u : a.eval x = .word j)
    (v : b.eval x = .word k) : ∃ n, Scalar.arithmetic t .add j k = .ok n := by
  unfold midpoint at ok
  split at ok <;> try contradiction
  next source subTy hi lo d =>
    obtain ⟨one,two,three,sign,width,pos⟩ := of_decide_eq_true ok
    subst source subTy lo
    obtain ⟨z,_,diff,_,den,_,div⟩ := operands (op := .checked t .div)
      (a := expr (.checked t .sub) hi a) (b := .word d) v
    cases den
    obtain ⟨y,_,_,hy,left,_,sub⟩ := operands diff
    cases u.symm.trans left
    simp only [Scalar.Op.run,Scalar.arithmetic,Integer.value,sign,Bool.false_and,
      Bool.false_eq_true,ite_false] at sub div
    split at sub <;> try contradiction
    next fit =>
      rw [Integer.fits_iff,ite_eq_right (by simp [sign])] at fit
      have le := Int.ofNat_le.mp (Int.le_of_sub_nonneg fit.1)
      change y < t.modulus at hy
      have lt := Nat.lt_of_le_of_lt (Nat.sub_le y j) hy
      rw [← Int.ofNat_sub le,Integer.encode_nat,Nat.mod_eq_of_lt lt] at sub
      cases sub
      have shrink : (y-j)/d ≤ y-j := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ pos)))
      have small := Nat.lt_of_le_of_lt shrink lt
      simp only [Nat.ne_of_gt pos,ite_false,false_and,ite_true] at div
      rw [← Int.ofNat_tdiv,Integer.encode_nat,Nat.mod_eq_of_lt small] at div
      cases div
      have room : j + (y-j)/d < limit t := by
        rw [limit,sign]; exact Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.add_le_add_left shrink j) (Nat.le_of_eq (Nat.add_sub_of_le le))) hy
      simp only [Scalar.arithmetic,Integer.value,sign,Bool.false_and,Bool.false_eq_true,ite_false,
        ← Int.natCast_add,(positive_exact width room).1,ite_true]
      exact ⟨_,rfl⟩

def inferred (fs : Ledger) (t : Integer) (k : Arithmetic) (a b : Value) : Bool :=
  (estimate fs t k a b).isSome || (decide (k = .add) && midpoint t a b)

theorem inferred_sound (h : Sound x fs) (ok : inferred fs t op a b = true)
    (l : bits (a.eval x) t.bits = some j) (r : bits (b.eval x) t.bits = some k) :
    ∃ n, Scalar.arithmetic t op j k = .ok n := by
  obtain ⟨u,left⟩ := bits_word l
  obtain ⟨v,right⟩ := bits_word r
  rcases Bool.or_eq_true_iff.mp ok with est|mid
  · obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp est
    obtain ⟨n,run,_⟩ := estimate_sound h u left v right found
    exact ⟨n,run⟩
  · obtain ⟨kind,pass⟩ := Bool.and_eq_true_iff.mp mid
    cases of_decide_eq_true kind
    exact midpoint_sound pass u v

def justified (fs : Ledger) : Op → List Value → Bool
  | .calc (.checked t k),[a,b] => inferred fs t k a b
  | .write s,[a,i,_] => decide (Claim.access s a i ∈ fs)
  | _,_ => false

theorem justified_sound (h : Sound x fs) {op : Op} (ok : justified fs op vs = true) :
    ∀ k, op.run (vs.map (Value.eval x)) ≠ some (.error k) := by
  intro k bad
  unfold justified at ok
  split at ok
  · obtain ⟨_,l,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨_,r,done⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,run⟩ := inferred_sound h ok l r
    simp [Scalar.Op.run,run,Except.map] at done
  · obtain ⟨_,len,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨_,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    have lt := h _ (of_decide_eq_true ok) _ _ len ix
    split at done <;> simp [Option.bind_eq_some_iff,Nat.not_le.mpr lt] at done
  · contradiction

end Oath.Source.Compose.Bounds
