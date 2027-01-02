import OathKernel.Adequacy.Contract

/- A mathematical request fixes the complete domain and its readout.
   The answer column is independent of the reconstructed program. Both
   words must fit before comparing the digits, including on signed i64. -/
namespace OathKernel.Adequacy
open Oath.BIR Oath.BIR.Generic Scalar
open OathKernel.BIR.Visits (Tests compareWord)
set_option backward.match.sparseCases false

structure BoundedClaim where
  name : Bytes
  input : Ty
  result : Ty
  domain : List Nat
  value : Nat → Nat
  witness : Nat

namespace BoundedClaim
variable (c : BoundedClaim)

def shape (l : Layout) :=
  8 ≤ c.input.width ∧ (8 ≤ c.result.width ∨ c.result = .bool) ∧
  l.params.map Prod.snd = [c.input] ∧ l.result = c.result

instance (l : Layout) : Decidable (c.shape l) := by unfold shape; infer_instance

def subject (p : Program) : Subject :=
  let domain := Descriptor.ty c.input ++ Descriptor.number c.witness ++
    c.domain.flatMap Descriptor.number
  let observation := Descriptor.ty c.result ++ c.domain.flatMap (fun n => Descriptor.number (c.value n))
  ⟨.bir33 [33,2],c.name,[],p.wire,[],p.wire,p.wire,domain,observation,[]⟩

def tests (a : Link) (x : Nat) : Tests :=
  let ans := observe .frozen (Bounded.inputs x) a.path
  (decide (x < 2^c.input.bits),true) ::
    compareWord c.result.bits (word c.result ans) (word c.result (.returned (c.value x)))

def Returns (a : Link) (x : Nat) :=
  x < 2^c.input.bits ∧ c.value x < 2^c.result.bits ∧
  Execution a.image.image.code (start a.signature (Bounded.inputs x) .frozen)
    (.returned (.word (c.value x)))

def query (p : Program) (a : Link) : Query Nat where
  subject := c.subject p
  witness := c.witness
  points := c.domain
  encode := Bounded.inputs
  required := (· ∈ c.domain)
  tests := c.tests a
  correct := c.Returns a

theorem read {p : Program} {a : Link} (link : Linked p (octets c.name) a)
    (sig : c.shape a.signature) (x : Nat) (ok : Agree (c.tests a x)) : c.Returns a x := by
  have lt : x < 2^c.input.bits := of_decide_eq_true (ok _ (.head _))
  have small : InBounds (a.signature.params.map Prod.snd) (Bounded.inputs x) := by
    rw [sig.2.2.1]
    exact single_input lt
  unfold tests at ok
  obtain ⟨n,bound,ans,exactValue⟩ := compare_read (t := c.result)
    (a := observe .frozen (Bounded.inputs x) a.path) (b := .returned (c.value x))
    (fun pair mem => ok pair (.tail _ mem))
  change Exit.returned (.word n) = .returned (.word (c.value x)) at exactValue
  cases exactValue
  exact ⟨lt,bound,reconstruct_sound link.2.2 small ans⟩

def check (p : Program) (r : Replay) : Bool :=
  (p.recover (octets c.name)).any fun a =>
    Validate.plainEntry a.image && decide (c.shape a.signature) &&
    c.domain.any (fun n => decide (n = c.witness)) &&
    r.check (c.query p a).job

structure Adequate (c : BoundedClaim) (p : Program) (r : Replay) (a : Link) : Prop where
  subject : r.actual = c.subject p
  linked : Linked p (octets c.name) a
  signature : c.shape a.signature
  point : ∀ x, x ∈ c.domain → c.Returns a x
  admitted : c.witness ∈ c.domain ∧ c.Returns a c.witness

/-- Relate a separately stated mathematical domain and function to the
    consumer table. Values outside that domain are immaterial. -/
def Interprets (dom : Nat → Bool) (value : Nat → Nat) :=
  ∀ x, (dom x = true ↔ x ∈ c.domain) ∧ (x ∈ c.domain → c.value x = value x)

theorem Adequate.mathematical {c : BoundedClaim} {value : Nat → Nat} (h : c.Adequate p r a)
    (spec : c.Interprets dom value) :
    dom c.witness = true ∧ ∀ x, dom x = true → x < 2^c.input.bits ∧ value x < 2^c.result.bits ∧
      Execution a.image.image.code (start a.signature (Bounded.inputs x) .frozen)
        (.returned (.word (value x))) := by
  refine ⟨(spec _).1.mpr h.admitted.1,fun x inside => ?_⟩
  have mem := (spec x).1.mp inside
  rw [← (spec x).2 mem]
  exact h.point x mem

theorem Adequate.signed {c : BoundedClaim} {value : Nat → Nat} (h : c.Adequate p r a)
    (input : c.input = .i64) (output : c.result = .i64) (spec : c.Interprets dom value) :
    Bounded.shape a.signature ∧ dom c.witness = true ∧
    ∀ x, dom x = true → value x < 2^63 ∧ Bounded.Returns a.image a.signature x (value x) := by
  obtain ⟨live,point⟩ := h.mathematical spec
  have shape := h.signature.2.2
  rw [input,output] at shape point
  refine ⟨shape,live,fun x yes => ?_⟩
  obtain ⟨lo,hi,run⟩ := point x yes
  exact ⟨hi,lo,run⟩

end BoundedClaim

theorem native_checked_bounded {c : BoundedClaim} {p : Program} {r : Replay}
    (ok : c.check p r = true) : ∃ a, c.Adequate p r a := by
  obtain ⟨a,found,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨head,replay⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prepared,member⟩ := Bool.and_eq_true_iff.mp head
  have shape := of_decide_eq_true (Bool.and_eq_true_iff.mp prepared).2
  obtain ⟨n,mem,eq⟩ := List.any_eq_true.mp member
  have live : c.witness ∈ c.domain := of_decide_eq_true eq ▸ mem
  have link := recovered found
  obtain ⟨same,point⟩ := (c.query p a).sound replay live
    (Query.exhaustive _ fun _ h => .tail _ h) (fun x _ => c.read link shape x)
  exact ⟨a,same,link,shape,point,live,point _ live⟩

end OathKernel.Adequacy
