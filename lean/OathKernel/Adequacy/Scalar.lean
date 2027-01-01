import OathKernel.Native
import OathKernel.BIR.Columns
import Oath.BIR.Generic.ScalarExecution

/- A consumer computes both columns from its request and the linked v33
   image. The public sequent compares the columns, including normality
   and range checks. Only the detached derivation comes from the prover. -/
namespace OathKernel.Adequacy
open Native GraphCheck Oath.BIR Oath.BIR.Generic Scalar
open OathKernel.BIR.Visits (Tests rows rows_read compareWord compare_exact)
set_option backward.match.sparseCases false

abbrev Proof := Sum Bytes Bytes
def Proof.okp1 (raw : Bytes) : Proof := .inl raw
def Proof.okc1 (raw : Bytes) : Proof := .inr raw

structure Replay where
  actual : Subject
  budget : Nat
  statement : Bytes
  proof : Proof

namespace Replay
variable {S : Type} {j : Job S} {r : Replay}

def matchesJob (j : Job S) (s : NativeStatement) : Bool :=
  bounded j.root && s.job.any fun b =>
    decide (b.expected = j.expected ∧ b.consumerPin = j.consumerPin ∧ b.root = body j.root)

def check (r : Replay) (j : Job S) : Bool :=
  (decodeNativeOKS1 r.statement).any fun s =>
    matchesJob j s && match r.proof with
      | .inl raw => (replayNativeOKP1 s r.actual r.budget raw).isSome
      | .inr raw => (replayNativeOKC1 s r.actual r.budget raw).isSome

structure Bound (r : Replay) (j : Job S) (s : NativeStatement) : Prop where
  decoded : decodeNativeOKS1 r.statement = some s
  built : s.job = some (JobAdapter.describe j)
  fits : Small j.root
  subject : r.actual = j.expected
  pin : pinBytes r.statement = j.consumerPin
  closed : ∃ e, checkGraph r.budget j.consumerPin e.inputs.2 = some e ∧
    e.last.frame.publicRows = j.root ∧ e.residual = []

private theorem bound {s : NativeStatement} {e : Evidence}
    (read : decodeNativeOKS1 r.statement = some s)
    (built : s.job = some (JobAdapter.describe j)) (fit : Small j.root)
    (ok : ExactBinding s r.actual r.budget e) : Bound r j s := by
  obtain ⟨_,_,b,job,_,pin⟩ := decodeNativeOKS1_canonical read
  cases Option.some.inj (built.symm.trans job)
  have eq := Option.some.inj (built.symm.trans ok.consumer)
  have same : j.consumerPin = e.inputs.1 := congrArg JobAdapter.ByteJob.consumerPin eq
  have valid := ok.checked
  rw [← same] at valid
  have closed := ok.replay _ built
  have sites : ∀ l, Cert.permit [] l = true ↔ ({j with permitted := fun _ => False}).permitted l :=
    fun _ => ⟨fun h => Bool.false_ne_true h,fun h => False.elim h⟩
  have link := ((JobAdapter.check_job_correspondence (j := {j with permitted := fun _ => False})
    fit sites).mp closed).2.1
  exact ⟨read,built,fit,link.subject,pin.symm,e,valid,link.root,ok.closed⟩

theorem checked (ok : r.check j = true) :
    ∃ s, r.Bound j s ∧ (j.Admission → j.Coverage → j.Adequacy → ∀ x, j.goal x) := by
  obtain ⟨s,read,accept⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨matchJob,replayed⟩ := Bool.and_eq_true_iff.mp accept
  obtain ⟨small,matchJob⟩ := Bool.and_eq_true_iff.mp matchJob
  obtain ⟨⟨a,p,t⟩,built,eq⟩ := (Option.any_eq_true ..).mp matchJob
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true eq
  have fit := bounded_iff.mp small
  change s.job = some (JobAdapter.describe j) at built
  split at replayed
  · obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp replayed
    exact ⟨s,bound read built fit (replayNativeOKP1_exact_binding proof).2,
      fun live cover sound => native_okp1_consumer_sound built fit live cover sound proof⟩
  · obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp replayed
    obtain ⟨_,_,_,_,_,link,_⟩ := replayNativeOKC1_exact_binding proof
    exact ⟨s,bound read built fit link,
      fun live cover sound => native_okc1_consumer_sound built fit live cover sound proof⟩

end Replay

abbrev Agree := OathKernel.BIR.Visits.Agrees

/-- Each input determines a block of comparisons. The witness is always
    included, even when the remaining list is empty. Equal blocks may
    share a derivation only when both columns agree literally. -/
structure Query (S : Type) where
  subject : Subject
  witness : S
  points : List S
  encode : S → Inputs
  required : S → Prop
  tests : S → Tests
  correct : S → Prop

namespace Query
variable {S : Type} (q : Query S)

def blocks := (q.witness :: q.points).map q.tests

def columns := q.blocks.eraseDups.flatten

/-- Factoring a wide domain needs a proof for every required input.
    Membership concerns the two columns before checking any equalities. -/
def Covers := ∀ x, q.required x → q.tests x ∈ q.blocks

theorem exhaustive (all : ∀ x, q.required x → x ∈ q.witness :: q.points) : q.Covers :=
  fun x req => List.mem_map.mpr ⟨x,all x req,rfl⟩

def env (x : S) := plain fun i => OathKernel.BIR.bits (q.encode x i) 64

def job : Job S where
  expected := q.subject
  root := rows q.columns
  consumerPin := Job.singlePin (rows q.columns)
  η := fun _ _ => False
  permitted := fun _ => False
  required := q.required
  represents := fun x ρ => ρ = q.env x
  correct := fun a x => a = q.subject ∧ q.correct x

theorem admission (live : q.required q.witness) : q.job.Admission :=
  ⟨q.witness,_,live,rfl,(rows_read ..).1⟩

theorem coverage : q.job.Coverage := fun x _ => ⟨q.env x,rfl,(rows_read ..).1⟩

theorem adequacy (all : q.Covers)
    (read : ∀ x, q.required x → Agree (q.tests x) → q.correct x) : q.job.Adequacy := by
  intro x ρ needed _ _ h
  have agree := (rows_read q.columns ρ q.job.η).2 h
  exact ⟨rfl,read x needed fun p mem =>
    agree p (List.mem_flatten.mpr ⟨_,List.mem_eraseDups.mpr (all x needed),mem⟩)⟩

theorem sound {r : Replay} (ok : r.check q.job = true) (live : q.required q.witness)
    (all : q.Covers)
    (read : ∀ x, q.required x → Agree (q.tests x) → q.correct x) :
    r.actual = q.subject ∧ ∀ x, q.required x → q.correct x := by
  obtain ⟨_,binding,proof⟩ := Replay.checked ok
  have goals := proof (q.admission live) q.coverage (q.adequacy all read)
  exact ⟨binding.subject,fun x req => (goals x req).2⟩

end Query

-- Only byte-valued inputs reach the linked decoder. Retain the literal
-- wire and exact entry name alongside the proof-independent descriptor.
def octets (raw : Bytes) := raw.map UInt8.toNat

structure Program where
  wire : Bytes
  fuel : Nat

def Program.recover (p : Program) (name : List Nat) := Scalar.recover (octets p.wire) name p.fuel

def Linked (p : Program) (name : List Nat) (a : Link) :=
  V31.decodeModule (octets p.wire) = some a.image ∧
  Recursion.Side.Linked a.image name p.fuel (.scalar a.signature a.path)

theorem recovered {p : Program} {a : Link} (h : p.recover name = some a) : Linked p name a := by
  obtain ⟨m,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,sig,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,path,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨read,sig,path⟩

def word (t : Ty) (a : Answer) : Option Nat :=
  if a.normal ∧ a.value < 2^t.bits then some a.value else none

theorem word_read (h : word t a = some n) :
    n < 2^t.bits ∧ Answers a (.returned (.word n)) := by
  unfold word at h
  split at h
  next ok => cases h; exact ⟨ok.2,Answer.returns ok.1⟩
  contradiction

theorem compare_read {t : Ty} (same : Agree (compareWord t.bits (word t a) (word t b))) :
    ∃ n, n < 2^t.bits ∧ Answers a (.returned (.word n)) ∧ Answers b (.returned (.word n)) := by
  obtain ⟨n,l,r⟩ := compare_exact (fun _ h => (word_read h).1) (fun _ h => (word_read h).1) same
  exact ⟨n,(word_read l).1,(word_read l).2,(word_read r).2⟩

theorem single_input (small : x < 2^t.bits) :
    InBounds [t] (Scalar.Bounded.inputs x) := by
  intro i ty slot
  cases i with
  | zero => cases slot; exact small
  | succ => contradiction

end OathKernel.Adequacy
