import Oath.Source.Aggregate.Refinement

/- A second invariant for mixed integer and memory loops. A fact is
   about an immutable source value. Neither a compiler NoWrap bit nor
   the bounds of a previous version of a variable constitute evidence. -/
namespace Oath.Source.Compose.Bounds
open Aggregate
open BIR.Generic (Integer Datum Arithmetic)
open BIR.Generic.Safety (Interval full limit full_mem positive_value predict predict_sound castRange cast_sound)
set_option backward.match.sparseCases false

inductive Claim where
  | range (v : Value) (i : Interval)
  | test (v : Value) (taken : Bool)
  | access (s : Sequence) (a i : Value)
  deriving DecidableEq

abbrev Ledger := List Claim

def Valid (x : Inputs) : Claim → Prop
  | .range v r => ∀ n, v.eval x = .word n → r.Mem n
  | .test v b => v.eval x = .word b.toNat
  | .access s a i => ∀ n j, size s (a.eval x) = some n → bits (i.eval x) 64 = some j → j < n

def Sound (x : Inputs) (fs : Ledger) := ∀ f ∈ fs, Valid x f

variable {x : Inputs} {fs : Ledger} {a b v : Value} {t : Integer}

theorem Sound.push (h : Sound x fs) (ok : Valid x f) : Sound x (f::fs) := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact ok
  · exact h _ m

def known (fs : Ledger) (v : Value) : Option Interval :=
  match v with
  | .word n => some ⟨n,n⟩
  | _ => fs.findSome? fun
    | .range a i => if a = v then some i else none
    | _ => none

theorem known_sound (h : Sound x fs) (ok : known fs v = some i) : Valid x (.range v i) := by
  unfold known at ok
  split at ok
  · cases ok; intro n e; cases e; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · obtain ⟨f,mem,hit⟩ := List.exists_of_findSome?_eq_some ok
    cases f <;> dsimp only at hit <;> try contradiction
    split at hit <;> try contradiction
    next eq => cases eq; cases hit; exact h _ mem

def interval (fs : Ledger) (t : Integer) (v : Value) : Interval :=
  let r := (known fs v).getD (full t)
  ⟨r.lo,min r.hi (t.modulus-1)⟩

theorem interval_sound (h : Sound x fs) (e : v.eval x = .word n) (lt : n < t.modulus) :
    (interval fs t v).Mem n := by
  have m : ((known fs v).getD (full t)).Mem n := by
    cases k : known fs v with
    | none => exact full_mem lt
    | some r => exact known_sound h k n e
  exact ⟨m.1,Nat.le_min.mpr ⟨m.2,Nat.le_sub_one_of_lt lt⟩⟩

def expr (op : Scalar.Op) (a b : Value) := apply (.calc op) [a,b]

theorem operands (ev : (expr op a b).eval x = .word n) :
    ∃ j k, a.eval x = .word j ∧ j < 2^op.input.width ∧ b.eval x = .word k ∧
      k < 2^op.input.width ∧ op.run j k = .ok n := by
  have run := applied ev (by intro eq; contradiction)
  obtain ⟨j,l,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨k,r,done⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨j,k,(bits_word l).1,(bits_word l).2,(bits_word r).1,(bits_word r).2,?_⟩
  change some (Except.map Datum.word (op.run j k)) = _ at done
  cases e : op.run j k <;> rw [e] at done <;> cases done; rfl

def compared (fs : Ledger) (t : Integer) (a b : Value) (op : Scalar.Pure) :=
  decide (Claim.test (expr (.binary t op) a b) true ∈ fs)

theorem compare_sound (h : Sound x fs) (ok : compared fs t a b op = true)
    (u : a.eval x = .word j) (v : b.eval x = .word k) :
    op.apply t j k = 1 := by
  have ev : (expr (.binary t op) a b).eval x = .word 1 := h _ (of_decide_eq_true ok)
  obtain ⟨_,_,left,_,right,_,eq⟩ := operands ev
  cases u.symm.trans left; cases v.symm.trans right
  exact Except.ok.inj eq

-- Only compare words as naturals where both signs are known.
def tight (fs : Ledger) (t : Integer) (a b : Value) (strict : Bool) :=
  if (interval fs t a).hi < limit t ∧ (interval fs t b).hi < limit t then
    let l := interval fs t a
    let r := interval fs t b
    Claim.range a ⟨l.lo,min l.hi (r.hi-strict.toNat)⟩ :: fs
  else fs

theorem tight_sound (h : Sound x fs) {strict : Bool}
    (u : a.eval x = .word j) (l : j < t.modulus) (v : b.eval x = .word k) (r : k < t.modulus)
    (le : t.value j + (strict.toNat : Int) ≤ t.value k) : Sound x (tight fs t a b strict) := by
  unfold tight
  split
  · next valid =>
    have left := interval_sound h u l
    have right := interval_sound h v r
    rw [positive_value (Nat.lt_of_le_of_lt left.2 valid.1),
      positive_value (Nat.lt_of_le_of_lt right.2 valid.2),← Int.natCast_add] at le
    apply h.push
    intro n e
    cases e.symm.trans u
    exact ⟨left.1,Nat.le_min.mpr ⟨left.2,Nat.le_sub_of_add_le (Nat.le_trans
      (Int.ofNat_le.mp le) right.2)⟩⟩
  · exact h

def refineTest (fs : Ledger) (v : Value) (taken : Bool) : Ledger :=
  match v,taken with
  | .app (.calc (.binary t .lt)) (.cons a (.cons b .nil)),true
  | .app (.calc (.binary t .ge)) (.cons a (.cons b .nil)),false => tight fs t a b true
  | .app (.calc (.binary t .le)) (.cons a (.cons b .nil)),true => tight fs t a b false
  | .app (.calc (.binary t .eq)) (.cons a (.cons b .nil)),false =>
    if compared fs t a b .le then tight fs t a b true else fs
  | _ ,_ => fs

def assumeTest (fs : Ledger) (v : Value) (taken : Bool) : Ledger :=
  .test v taken :: refineTest fs v taken

theorem assume_sound (h : Sound x fs) {taken : Bool} (ev : v.eval x = .word taken.toNat) :
    Sound x (assumeTest fs v taken) := by
  refine Sound.push ?_ ev
  unfold refineTest
  split
  · next t a b =>
    obtain ⟨_,_,u,l,w,r,run⟩ := operands (op := .binary t .lt) (a := a) (b := b) ev
    simp [Scalar.Op.run,Scalar.Pure.apply] at run
    exact tight_sound h u l w r (Int.add_one_le_of_lt run)
  · next t a b =>
    obtain ⟨_,_,u,l,w,r,run⟩ := operands (op := .binary t .ge) (a := a) (b := b) ev
    simp [Scalar.Op.run,Scalar.Pure.apply] at run
    exact tight_sound h u l w r (Int.add_one_le_of_lt run)
  · next t a b =>
    obtain ⟨_,_,u,l,w,r,run⟩ := operands (op := .binary t .le) (a := a) (b := b) ev
    simp [Scalar.Op.run,Scalar.Pure.apply] at run
    exact tight_sound h u l w r (by simpa using run)
  · next t a b =>
    split
    · next yes =>
      obtain ⟨_,_,u,l,w,r,run⟩ := operands (op := .binary t .eq) (a := a) (b := b) ev
      have le := compare_sound h yes u w
      simp [Scalar.Op.run,Scalar.Pure.apply] at run le
      exact tight_sound h u l w r (Int.add_one_le_of_lt (Int.lt_of_not_ge
        (fun rev => run (Int.le_antisymm le rev))))
    · exact h
  · exact h

def orderedSub (fs : Ledger) (t : Integer) (a b : Value) :=
  !t.signed && compared fs t b a .lt

theorem ordered_sound (h : Sound x fs) (u : a.eval x = .word j) (v : b.eval x = .word k)
    (ok : orderedSub fs t a b = true) : k ≤ j := by
  obtain ⟨s,c⟩ := Bool.and_eq_true_iff.mp ok
  have lt := compare_sound h c v u
  simp [Scalar.Pure.apply,Integer.value,(Bool.not_eq_true' _).mp s] at lt
  exact Nat.le_of_lt lt

def estimate (fs : Ledger) (t : Integer) (op : Arithmetic) (a b : Value) :=
  if 0 < t.bits then predict t op (interval fs t a) (interval fs t b) (orderedSub fs t a b)
  else none

theorem estimate_sound (h : Sound x fs) (u : a.eval x = .word j) (l : j < t.modulus)
    (v : b.eval x = .word k) (r : k < t.modulus) (ok : estimate fs t op a b = some e) :
    ∃ n, Scalar.arithmetic t op j k = .ok n ∧ e.range.Mem n := by
  unfold estimate at ok
  split at ok <;> try contradiction
  next width =>
    obtain ⟨n,run,good⟩ := predict_sound width (interval_sound h u l) (interval_sound h v r)
      l (ordered_sound h u v) ok
    exact ⟨n,by rw [Scalar.arithmetic_agrees,run],good.1⟩

end Oath.Source.Compose.Bounds
