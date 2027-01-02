import OathKernel.Native.Statement
import Oath.SHA256

/- Native OKS1 describes a candidate. Replay always takes the consumer's
   own statement and the current subject separately from the evidence. -/
namespace OathKernel.Native
open GraphCheck

set_option backward.match.sparseCases false

private def take64 : Reader Nat := fun bs => do
  let (bytes,rest) := bs.splitAt 8
  guard (bytes.length = 8)
  return (Cert.uint bytes 0 8,rest)

private def takeBlob : Reader Bytes := fun bs => do
  let (n,bs) ← take64 bs
  guard (n ≤ byteCap)
  let (bytes,rest) := bs.splitAt n
  guard (bytes.length = n)
  return (bytes,rest)

private def takeEdit : Reader EditSite := fun bs => do
  let (fn,bs) ← take64 bs
  let (block,bs) ← take64 bs
  let (instruction,bs) ← take64 bs
  return (⟨fn,block,instruction⟩,bs)

private def readSubject (desc : Bytes) : Option Subject := do
  let tag :: bs := desc | none
  let (profile,bs) ← takeBlob bs
  let target ← match tag with
    | 0 => if profile.isEmpty then some JobTarget.sourceFragment else none
    | 1 => some (.bir33 profile)
    | 2 => some (.wasm profile)
    | 3 => some (.x64 profile)
    | _ => none
  let (entry,bs) ← takeBlob bs
  let (links,bs) ← take64 bs
  guard (links ≤ bs.length / 8)
  let (linked,bs) ← many takeBlob links bs
  let (original,bs) ← takeBlob bs
  let (count,bs) ← take64 bs
  guard (count ≤ bs.length / 24)
  let (edits,bs) ← many takeEdit count bs
  let (candidate,bs) ← takeBlob bs
  let (released,bs) ← takeBlob bs
  let (domain,bs) ← takeBlob bs
  let (observation,bs) ← takeBlob bs
  let (externalPolicy,bs) ← takeBlob bs
  let (permissions,rest) ← take64 bs
  guard (permissions = 0 ∧ rest.isEmpty)
  return ⟨target,entry,linked,original,edits,candidate,released,domain,observation,externalPolicy⟩

def nativeHeader : Bytes := [79,75,83,1,78,1]

private def checksum (raw : Bytes) : Bool :=
  let (data,sum) := raw.splitAt (raw.length - 32)
  decide ((Oath.sha256 ⟨data.toArray⟩).data.toList = sum)

def descriptorBytes (raw : Bytes) := (raw.drop 10).take (Cert.uint raw 6 4)
def pinBytes (raw : Bytes) := (raw.take (raw.length - 32)).drop (10 + Cert.uint raw 6 4)

private def candidate (raw : Bytes) : Option NativeStatement := do
  guard (42 < raw.length ∧ raw.length ≤ byteCap ∧ 10 + Cert.uint raw 6 4 < raw.length - 32)
  guard (checksum raw)
  let expected ← readSubject (descriptorBytes raw)
  let graph ← layout (pinBytes raw)
  return ⟨expected,graph.parts⟩

/-- The OKC1 descriptor must be closed. Reconstruct the fixed G 03 pin
    from public rows, descriptor assignments and ordered imports. -/
def decodeNativeOKS1 (raw : Bytes) : Option NativeStatement :=
  if raw.take 6 = nativeHeader then do
    let s ← candidate raw
    let b ← s.job
    if b.consumerPin = pinBytes raw ∧ Cert.descriptor s.expected [] = descriptorBytes raw then
      some s
    else none
  else none

theorem decodeNativeOKS1_canonical {raw : Bytes} {s : NativeStatement}
    (h : decodeNativeOKS1 raw = some s) :
    raw.take 6 = nativeHeader ∧ Cert.descriptor s.expected [] = descriptorBytes raw ∧
      ∃ b, s.job = some b ∧ b.expected = s.expected ∧ b.consumerPin = pinBytes raw := by
  unfold decodeNativeOKS1 at h
  split at h
  next head =>
    obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,job,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next eq =>
      cases h
      exact ⟨head,eq.2,b,job,NativeStatement.job_subject job,eq.1⟩
    contradiction
  contradiction

private def openOKP1 (raw : Bytes) : Option Codec.Streams := do
  guard (40 < raw.length ∧ raw.length ≤ byteCap + 40 ∧ raw.take 4 = [79,75,80,49])
  let n := Cert.uint raw 4 4
  guard (0 < n ∧ 8+n < raw.length-32 ∧ checksum raw)
  return ((raw.drop 8).take n,(raw.drop (8+n)).take (raw.length-40-n))

-- As in decode_proof, the raw branch dispatches on G. The consumer pin
-- comparison and checkGraph enforce the complete fixed-width grammar.
def expandOKP1 (budget : Nat) (x : Codec.Streams) : Option Codec.Streams :=
  if x.1.head? = some 71 then some x
  else if x.1.head? = some (Codec.tag .C) then Codec.expand .C budget x
  else if x.1.head? = some (Codec.tag .D) then Codec.expand .D budget x
  else none

def decodeNativeOKP1 (raw : Bytes) (budget : Nat) : Option Codec.Streams :=
  (openOKP1 raw).bind (expandOKP1 budget)

-- A consumer can construct a statement in memory. Apply the same u64 and
-- whole-envelope bounds that would apply to its serialized OKS1.
private def pinnedJob (s : NativeStatement) : Option JobAdapter.ByteJob := do
  let b ← s.job
  if Cert.valid s.expected [] ∧ 42 + (Cert.descriptor s.expected []).length +
      b.consumerPin.length ≤ byteCap then some b else none

def replayNativeOKP1 (s : NativeStatement) (actual : Subject) (budget : Nat) (raw : Bytes) :
    Option Evidence := do
  let b ← pinnedJob s
  let x ← decodeNativeOKP1 raw budget
  JobAdapter.checkJob b actual budget x.1 x.2 (Cert.permit [])

def replayNativeOKC1 (s : NativeStatement) (actual : Subject) (budget : Nat) (raw : Bytes) :
    Option Cert.Report := do
  let b ← pinnedJob s
  let r ← Cert.check_cert_standalone b actual budget raw []
  if r.mask = 0 ∧ r.residual = [] then some r else none

variable {s : NativeStatement} {actual : Subject} {budget : Nat} {raw : Bytes}
  {e : Evidence} {r : Cert.Report}

/-- Literal binding to the consumer's subject, pin and last request.
    No injectivity property of either checksum is required. -/
structure ExactBinding (s : NativeStatement) (actual : Subject) (budget : Nat)
    (e : Evidence) : Prop where
  subject : actual = s.expected
  consumer : s.job = some ⟨s.expected,e.inputs.1,body e.last.frame.publicRows⟩
  checked : checkGraph budget e.inputs.1 e.inputs.2 = some e
  closed : e.residual = []
  replay : ∀ b, s.job = some b →
    JobAdapter.checkJob b actual budget e.inputs.1 e.inputs.2 (Cert.permit []) = some e

private theorem bindJob {b : JobAdapter.ByteJob} {x : Codec.Streams}
    (job : pinnedJob s = some b)
    (ok : JobAdapter.checkJob b actual budget x.1 x.2 (Cert.permit []) = some e) :
    x = e.inputs ∧ ExactBinding s actual budget e := by
  have built : s.job = some b := by
    obtain ⟨j,built,job⟩ := Option.bind_eq_some_iff.mp job
    split at job
    · exact built.trans job
    contradiction
  have accepted := ok
  unfold JobAdapter.checkJob at ok
  split at ok
  · contradiction
  next same =>
    obtain ⟨v,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next final =>
      have eq := Option.some.inj ok
      subst e
      have pin : x.1 = b.consumerPin := Decidable.of_not_not (fun h => same (.inr (.inl h)))
      have subj : actual = b.expected := Decidable.of_not_not (fun h => same (.inr (.inr h)))
      have input := (graph_decode checked).exactInputs
      refine ⟨input.symm,subj.trans (NativeStatement.job_subject built),?_,?_,?_,?_⟩
      · rw [input,show (x.1,x.2).1 = b.consumerPin from pin,final.1,← NativeStatement.job_subject built]
        exact built
      · rw [input]; exact checked
      · cases h : v.residual with
        | nil => rfl
        | cons a tail =>
          have denied := List.all_eq_true.mp final.2 a (by rw [h]; exact .head _)
          exact (Bool.false_ne_true denied).elim
      · intro b h
        rw [← Option.some.inj (built.symm.trans h),input]
        exact accepted
    contradiction

theorem replayNativeOKP1_exact_binding (h : replayNativeOKP1 s actual budget raw = some e) :
    decodeNativeOKP1 raw budget = some e.inputs ∧ ExactBinding s actual budget e := by
  obtain ⟨b,job,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨eq,bound⟩ := bindJob (x := x) job h
  exact ⟨eq ▸ read,bound⟩

theorem replayNativeOKC1_exact_binding (h : replayNativeOKC1 s actual budget raw = some r) :
    ∃ c e, Cert.decode_cert raw = some c ∧ c.descriptor = Cert.descriptor s.expected [] ∧
      Codec.expand .D budget c.compact = some e.inputs ∧ ExactBinding s actual budget e ∧
      c.mask = 0 ∧ r.mask = 0 ∧ r.residual = e.residual := by
  obtain ⟨b,job,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨report,cert,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next closed =>
    have same := Option.some.inj h
    subst report
    obtain ⟨c,read,cert⟩ := Option.bind_eq_some_iff.mp cert
    unfold Cert.check_cert at cert
    split at cert
    next header =>
      obtain ⟨x,expand,cert⟩ := Option.bind_eq_some_iff.mp cert
      obtain ⟨v,checked,cert⟩ := Option.bind_eq_some_iff.mp cert
      obtain ⟨eq,bound⟩ := bindJob (x := x) job checked
      dsimp only at cert
      split at cert
      next mask =>
        have reportEq : Cert.report [] v = r := Option.some.inj cert
        subst r
        refine ⟨c,v,read,?_,eq ▸ expand,bound,mask.symm.trans closed.1,closed.1,rfl⟩
        rw [← bound.subject]
        exact header.2.2.2.2.1
      nomatch cert
    nomatch cert
  nomatch h

end OathKernel.Native
