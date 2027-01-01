import OathKernel.Adequacy.Bounded
import Oath.BIR.Generic.Reference
import Oath.BIR.EntryDenial

/- The consumer chooses both images and the complete interval. A proof
   of agreement on that interval must also establish that the reference
   denies every other represented input at its entry. -/
namespace OathKernel.Adequacy
open Oath.BIR Oath.BIR.Generic Scalar
open Recursion (Side Direct.shape Prefix Endpoint Rejects)
open OathKernel.BIR.Visits (Tests compareWord)
set_option backward.match.sparseCases false

namespace Comparison
variable (c : Reference.Request)

def subject (p q : Program) : Subject :=
  let domain := Descriptor.ty c.input ++ Descriptor.number c.interval.lo ++
    Descriptor.number c.interval.hi ++ Descriptor.number c.witness
  ⟨.bir33 [33,3],c.implementation.map UInt8.ofNat,[c.reference.map UInt8.ofNat,p.wire],
   p.wire,[],q.wire,q.wire,domain,Descriptor.ty c.result,[]⟩

def points := List.range' c.interval.lo (c.interval.hi - c.interval.lo + 1)

theorem inside {x : Nat} (h : c.interval.inside x = true) :
    x ∈ points c ∧ x ≤ c.interval.hi := by
  obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp h
  have lo := of_decide_eq_true low
  have hi := of_decide_eq_true high
  exact ⟨List.mem_range'.mpr ⟨x - c.interval.lo,Nat.lt_succ_of_le (Nat.sub_le_sub_right hi _),
    by rw [Nat.one_mul,Nat.add_sub_of_le lo]⟩,hi⟩

-- A normal frozen observation is unchanged by the special treatment
-- of requires failures in contract mode.
theorem contract_return {t : Path} {x : Inputs} {n : Nat}
    (h : Answers (observe .frozen x t) (.returned (.word n))) :
    Answers (observe .contract x t) (.returned (.word n)) := by
  induction t with
  | returned => exact h
  | guard _ _ _ ih =>
    rw [observe] at h ⊢
    split at h <;> first | contradiction | (rw [ite_eq_left (by assumption)]; exact ih h)
  | branch _ _ _ _ ih jh =>
    rw [observe] at h ⊢
    split at h
    · rw [ite_eq_left (by assumption)]; exact ih h
    · rw [ite_eq_right (by assumption)]; exact jh h
  | trap => simp [observe,Answers] at h
  | enter _ e | resume _ e => nomatch e

variable (a b : Link)

def tests (x : Nat) : Tests :=
  let input := Bounded.inputs x
  let deny := Prefix.accepts c.interval c.input (Prefix.read Endpoint.scalar a.path)
  (deny,true) :: compareWord c.result.bits (word c.result (observe .frozen input a.path))
    (word c.result (observe .frozen input b.path))

def Denial :=
  ∀ x, x < 2^c.input.bits → c.interval.inside x = false →
    Execution a.image.image.code (start a.signature (Bounded.inputs x) .contract) .denied ∧
    (a.image.frames.length = 1 →
      Rejects a.image.image.code (start a.signature (Bounded.inputs x) .frozen))

def Normal (x : Nat) :=
  x < 2^c.input.bits ∧ ∃ v, v < 2^c.result.bits ∧
    Execution a.image.image.code (start a.signature (Bounded.inputs x) .frozen) (.returned (.word v)) ∧
    Execution b.image.image.code (start b.signature (Bounded.inputs x) .frozen) (.returned (.word v)) ∧
    Execution a.image.image.code (start a.signature (Bounded.inputs x) .contract) (.returned (.word v))

def query (p q : Program) (xs : List Nat) : Query Nat where
  subject := subject c p q
  witness := c.witness
  points := xs
  encode := Bounded.inputs
  required := fun x => c.interval.inside x = true
  tests := tests c a b
  correct := fun x => Normal c a b x ∧ Denial c a

theorem read {p q : Program} (left : Linked p c.reference a)
    (right : Linked q c.implementation b) (sig : Recursion.Direct.shape c a.signature b.signature)
    (x : Nat) (yes : c.interval.inside x = true) (ok : Agree (tests c a b x)) :
    Normal c a b x ∧ Denial c a := by
  obtain ⟨_,_,l,r,_,_,hi⟩ := sig
  have small := Nat.lt_of_le_of_lt (inside c yes).2 hi
  have fits {i : Nat} (lt : i < 2^c.input.bits) :
      InBounds (a.signature.params.map Prod.snd) (Bounded.inputs i) := by
    rw [l]; exact single_input lt
  have fit : InBounds (b.signature.params.map Prod.snd) (Bounded.inputs x) := by
    rw [r]; exact single_input small
  have front : Prefix.accepts c.interval c.input (Prefix.read Endpoint.scalar a.path) = true :=
    ok _ (.head _)
  obtain ⟨v,range,u,w⟩ := compare_read (t := c.result)
    (a := observe .frozen (Bounded.inputs x) a.path) (b := observe .frozen (Bounded.inputs x) b.path)
    (fun pair mem => ok pair (.tail _ mem))
  refine ⟨⟨small,v,range,reconstruct_sound left.2.2 (fits small) u,
    reconstruct_sound right.2.2 fit w,reconstruct_sound left.2.2 (fits small) (contract_return u)⟩,?_⟩
  intro i lt outside
  have deny := Prefix.outside front lt outside
  exact ⟨Side.denies left.2 (fits lt) deny,fun one => Side.rejected left.2 one (fits lt) deny⟩

def ready :=
  Validate.plainEntry a.image && Validate.plainEntry b.image &&
  decide (Recursion.Direct.shape c a.signature b.signature) && c.interval.inside c.witness

def check (p q : Program) (r : Replay) :=
  (p.recover c.reference).any fun l => (q.recover c.implementation).any fun u =>
    ready c l u && decide (c.interval.hi - c.interval.lo ≤ cap) &&
    r.check (query c l u p q (points c)).job

structure Result (c : Reference.Request) (p q : Program) (r : Replay) (a b : Link) : Prop where
  subject : r.actual = Comparison.subject c p q
  reference : Linked p c.reference a
  implementation : Linked q c.implementation b
  adequate : Recursion.Direct.Adequate c a.image b.image a.signature b.signature
  exact : ∀ x, c.interval.inside x = true → Normal c a b x
  denied : ∀ x, x < 2^c.input.bits → (c.interval.inside x = false ↔
    Execution a.image.image.code (start a.signature (Bounded.inputs x) .contract) .denied)
  entry : Denial c a

end Comparison

open Comparison

theorem checked_specification_on {c : Reference.Request} {p q : Program} {a b : Link} {r : Replay}
    (left : p.recover c.reference = some a) (right : q.recover c.implementation = some b)
    (ok : ready c a b = true) (all : (query c a b p q xs).Covers)
    (replay : r.check (query c a b p q xs).job = true) : Result c p q r a b := by
  obtain ⟨head,live⟩ := Bool.and_eq_true_iff.mp ok
  have shape := of_decide_eq_true (Bool.and_eq_true_iff.mp head).2
  have l := recovered left
  have u := recovered right
  obtain ⟨binding,valid⟩ := (query c a b p q xs).sound replay live all
    (Comparison.read c a b l u shape)
  have good (x) (yes : c.interval.inside x = true) : Normal c a b x := (valid x yes).1
  have deny : Denial c a := (valid c.witness live).2
  have point (x) (yes : c.interval.inside x = true) : x < 2^c.input.bits ∧
      Recursion.Direct.Agree a.image b.image a.signature b.signature x := by
    obtain ⟨small,v,_,one,two,_⟩ := good x yes
    exact ⟨small,v,one,two⟩
  refine ⟨binding,l,u,⟨shape,point,fun i lt out => (deny i lt out).1,
    live,(point _ live).2⟩,good,?_,deny⟩
  intro x lt
  refine ⟨fun out => (deny x lt out).1,fun stopped => ?_⟩
  cases h : c.interval.inside x with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,fin⟩ := good x h
    have wrong := fin.deterministic stopped
    contradiction

theorem native_checked_reference {c : Reference.Request} {p q : Program} {r : Replay}
    (ok : Comparison.check c p q r = true) : ∃ a b, Result c p q r a b := by
  obtain ⟨a,left,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨b,right,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨head,replay⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨a,b,checked_specification_on left right (Bool.and_eq_true_iff.mp head).1
    (Query.exhaustive _ fun _ h => .tail _ (inside c h).1) replay⟩

/- The consumer selects the operation, typed arguments, admission witness
   and any reference image before reading a certificate. An expected
   descriptor digest is an additional check. Literal equality of subjects
   follows from the replay itself, independently of digest equality. -/
abbrev Specification := Sum (Contract × Option Bytes) (Sum BoundedClaim (Reference.Request × Program))

namespace Specification

def contract (c : Contract) (source : Option Bytes) : Specification := .inl (c,source)
def mathematical (c : BoundedClaim) : Specification := .inr (.inl c)
def reference (c : Reference.Request) (p : Program) : Specification := .inr (.inr (c,p))

def subject (s : Specification) (p : Program) : Subject :=
  match s with
  | .inl (c,src) => Contracts.subject c p src
  | .inr (.inl c) => c.subject p
  | .inr (.inr (c,ref)) => Comparison.subject c ref p

def check (s : Specification) (p : Program) (expected : Bytes) (r : Replay) : Bool :=
  decide (expected = Cert.digest (Cert.descriptor r.actual [])) &&
    match s with
    | .inl (c,src) => checkContract c p src r
    | .inr (.inl c) => c.check p r
    | .inr (.inr (c,ref)) => Comparison.check c ref p r

def Adequate (s : Specification) (p : Program) (r : Replay) : Prop :=
  match s with
  | .inl (c,src) => ∃ a, ContractResult c p src r a
  | .inr (.inl c) => ∃ a, c.Adequate p r a
  | .inr (.inr (c,ref)) => ∃ a b, Result c ref p r a b

end Specification

theorem native_checked_specification {s : Specification} {p : Program} {r : Replay}
    (ok : s.check p expected r = true) :
    expected = Cert.digest (Cert.descriptor r.actual []) ∧ r.actual = s.subject p ∧
      s.Adequate p r := by
  obtain ⟨digest,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true digest,?_⟩
  rcases s with ⟨c,src⟩ | c | ⟨c,ref⟩
  · obtain ⟨a,h⟩ := native_checked_contract (c := c) (source := src) (p := p) (r := r) ok
    exact ⟨h.subject,a,h⟩
  · obtain ⟨a,h⟩ := native_checked_bounded (c := c) (p := p) (r := r) ok
    exact ⟨h.subject,a,h⟩
  · obtain ⟨a,b,h⟩ := native_checked_reference (c := c) (p := ref) (q := p) (r := r) ok
    exact ⟨h.subject,a,b,h⟩

end OathKernel.Adequacy
