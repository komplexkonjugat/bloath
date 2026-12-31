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

-- Only word-valued results participate in the inequalities. Every
-- nontrivial edge below has a successful comparison as its witness.
def number (x : Inputs) (v : Value) :=
  match v.eval x with
  | .word n => n
  | _ => 0

def edge : Claim → Option (Scalar.OrderFact Value)
  | .test (.app (.calc (.binary t op)) (.cons a (.cons b .nil))) taken =>
    if t.signed then none else Scalar.OrderFact.orient a b op taken
  | _ => none

theorem edge_sound (h : Sound x fs) :
    ∀ e ∈ fs.filterMap edge, e.TrueAt (number x) := by
  intro e mem
  obtain ⟨f,member,hit⟩ := List.mem_filterMap.mp mem
  have ev := h f member
  unfold edge at hit
  split at hit <;> try contradiction
  next t op a b taken =>
    split at hit <;> try contradiction
    next sign =>
      obtain ⟨_,_,u,_,v,_,run⟩ := operands (op := .binary t op) (a := a) (b := b) ev
      refine Scalar.OrderFact.orient_sound (Bool.eq_false_iff.mpr sign) ?_ hit
      simp only [number,u,v]
      exact Except.ok.inj run

def restrict (fs : Ledger) (t : Integer) (a b : Value) (op : Scalar.Pure) (taken : Bool) :=
  let bound := interval fs t
  match Scalar.OrderFact.orient a b op taken with
  | none => fs
  | some e => .range a (e.narrow a bound (bound a)) ::
              .range b (e.narrow b bound (bound b)) :: fs

theorem restrict_sound (h : Sound x fs) (sign : t.signed = false)
    (ev : (expr (.binary t op) a b).eval x = .word taken.toNat) :
    Sound x (restrict fs t a b op taken) := by
  obtain ⟨j,k,u,l,v,r,run⟩ := operands ev
  unfold restrict
  dsimp only
  split
  · exact h
  · next e hit =>
    have order : e.TrueAt (number x) := by
      refine Scalar.OrderFact.orient_sound sign ?_ hit
      simp only [number,u,v]
      exact Except.ok.inj run
    have left := interval_sound (t := t) h u l
    have right := interval_sound (t := t) h v r
    have pair : (interval fs t e.lower).Mem (number x e.lower) ∧
        (interval fs t e.upper).Mem (number x e.upper) := by
      cases op <;> cases taken <;> cases hit <;> simp only [number,u,v] <;> constructor <;> assumption
    refine (h.push ?_).push ?_
    · intro n eq
      cases v.symm.trans eq
      simpa only [number,v] using Scalar.OrderFact.narrow_sound (v := b) order pair.1 pair.2
        (by simpa only [number,v] using right)
    · intro n eq
      cases u.symm.trans eq
      simpa only [number,u] using Scalar.OrderFact.narrow_sound (v := a) order pair.1 pair.2
        (by simpa only [number,u] using left)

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
  .test v taken ::
    match v with
    | .app (.calc (.binary t op)) (.cons a (.cons b .nil)) =>
      if t.signed then refineTest fs v taken else restrict (refineTest fs v taken) t a b op taken
    | _ => refineTest fs v taken

private theorem refine_sound (h : Sound x fs) {taken : Bool} (ev : v.eval x = .word taken.toNat) :
    Sound x (refineTest fs v taken) := by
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

theorem assume_sound (h : Sound x fs) {taken : Bool} (ev : v.eval x = .word taken.toNat) :
    Sound x (assumeTest fs v taken) := by
  refine Sound.push ?_ ev
  have ok := refine_sound h ev
  split
  · split
    · exact ok
    · next sign => exact restrict_sound ok (Bool.eq_false_iff.mpr sign) ev
  · exact ok

def below (upper : List Value) (v : Value) : Bool :=
  decide (v ∈ upper) ||
    match v with
    | .app (.calc (.binary _ .land)) (.cons a (.cons b .nil)) => below upper a || below upper b
    | .app (.calc (.checked t .shr)) (.cons a (.cons _ .nil)) => !t.signed && below upper a
    | _ => false

theorem below_sound {upper : List Value} (h : ∀ a ∈ upper, number x a ≤ n)
    (ev : v.eval x = .word j) (ok : below upper v = true) : j ≤ n := by
  induction v using below.induct generalizing j
  rename_i v ih
  rw [below.eq_def] at ok
  rcases Bool.or_eq_true_iff.mp ok with yes|yes
  · simpa only [number,ev] using h _ (of_decide_eq_true yes)
  split at yes
  · rename_i t a b
    obtain ⟨l,r,u,_,w,_,run⟩ := operands (op := .binary t .land) (a := a) (b := b) ev
    cases run
    have m := BIR.Generic.Safety.mask_le t.bits l r
    rcases Bool.or_eq_true_iff.mp yes with first|second
    · exact Nat.le_trans m.1 (ih.1 u first)
    · exact Nat.le_trans m.2 (ih.2 w second)
  · rename_i t a b
    obtain ⟨_,_,u,_,_,_,run⟩ := operands (op := .checked t .shr) (a := a) (b := b) ev
    obtain ⟨sign,smaller⟩ := Bool.and_eq_true_iff.mp yes
    exact Nat.le_trans (Scalar.shr_le ((Bool.not_eq_true' _).mp sign) run) (ih u smaller)
  · contradiction

def orderedSub (fs : Ledger) (t : Integer) (a b : Value) :=
  let es := fs.filterMap edge
  !t.signed && below (Scalar.OrderFact.predecessors es es.length [a]) b

theorem ordered_sound (h : Sound x fs) (u : a.eval x = .word j) (v : b.eval x = .word k)
    (ok : orderedSub fs t a b = true) : k ≤ j := by
  obtain ⟨_,c⟩ := Bool.and_eq_true_iff.mp ok
  refine below_sound (Scalar.OrderFact.predecessors_sound (edge_sound h) _ ?_) v c
  intro z mem
  cases List.mem_singleton.mp mem
  simp only [number,u,Nat.le_refl]

def estimate (fs : Ledger) (t : Integer) (op : Arithmetic) (a b : Value) :=
  if 0 < t.bits then predict t op (interval fs t a) (interval fs t b)
    (decide (op = .sub) && orderedSub fs t a b)
  else none

theorem estimate_sound (h : Sound x fs) (u : a.eval x = .word j) (l : j < t.modulus)
    (v : b.eval x = .word k) (r : k < t.modulus) (ok : estimate fs t op a b = some e) :
    ∃ n, Scalar.arithmetic t op j k = .ok n ∧ e.range.Mem n := by
  unfold estimate at ok
  split at ok <;> try contradiction
  next width =>
    obtain ⟨n,run,good⟩ := predict_sound width (interval_sound h u l) (interval_sound h v r)
      l (fun p => ordered_sound h u v (Bool.and_eq_true_iff.mp p).2) ok
    exact ⟨n,by rw [Scalar.arithmetic_agrees,run],good.1⟩

end Oath.Source.Compose.Bounds
