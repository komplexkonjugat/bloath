import OathKernel.Native
import Oath.BIR.Generic.Reference
import Oath.SHA256

/- The consumer chooses the ordered graph and descriptor before opening
   the evidence. Hashes identify files; no proof uses hash injectivity. -/
namespace OathKernel.Replay
open Native GraphCheck
set_option backward.match.sparseCases false

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def hex (bs : Bytes) : String :=
  String.ofList (bs.flatMap fun x => [(x.toNat / 16).digitChar,(x.toNat % 16).digitChar])

def sha (bs : Bytes) : Bytes := (Oath.sha256 ⟨bs.toArray⟩).data.toList

def checksum (data : Bytes) := data ++ sha data

def encodeStatement (s : NativeStatement) : Option Bytes := do
  let b ← s.job
  let desc := Cert.descriptor s.expected []
  guard (Cert.valid s.expected [] ∧ 42 + desc.length + b.consumerPin.length ≤ byteCap)
  return checksum (nativeHeader ++ Cert.le 4 desc.length ++ desc ++ b.consumerPin)

-- A point's typed coordinate and its specification are in the descriptor.
-- Length delimit all binary fields, including the reference image.
private def identity (tag : String) (extra : Bytes) (s : NativeStatement) : Option String := do
  let raw ← encodeStatement s
  return hex (sha (bytes tag ++ Cert.blob extra ++ raw))

def nativeScalarHash := identity "oath.native.scalar.v1" []
def nativeViewHash := identity "oath.native.views.v1" []
def nativePointHash := identity "oath.native.point.v1" []

private def word : Oath.BIR.Ty → String
  | .i64 => "i64"
  | .bool => "bool"
  | t => s!"u{t.width}"

-- This component is the image identity shared with the Blood reference
-- reader. The native lock additionally commits to both names, the
-- admission witness, the statement and the exact reference bytes.
def referenceImage (r : Oath.BIR.Reference.Request) (wire : Bytes) :=
  let abi := s!"{word r.input}->{word r.result}"
  bytes s!"oath.reference.v1\noath-bir-v4\n{abi}\n{r.interval.lo}:{r.interval.hi}\n" ++ wire

def nativeReferenceHash (r : Oath.BIR.Reference.Request) (wire : Bytes)
    (s : NativeStatement) : Option String := do
  guard ((r.reference ++ r.implementation).all (· < 256))
  let fields := [r.reference.map Nat.toUInt8,r.implementation.map Nat.toUInt8,
    bytes (toString r.witness),referenceImage r wire]
  identity "oath.native.reference.v1" (fields.flatMap Cert.blob) s

set_option genCtorIdx false in
inductive Role where
  | scalar
  | views
  | point
  | reference (request : Oath.BIR.Reference.Request) (image : Bytes)

def Role.hash : Role → NativeStatement → Option String
  | .scalar => nativeScalarHash
  | .views => nativeViewHash
  | .point => nativePointHash
  | .reference r image => nativeReferenceHash r image

structure Pin where
  role : Role
  statement : NativeStatement
  digest : String

-- Compare the entire encoding as well as the decoded job. In particular
-- a correct checksum on an alternative statement grants no authority.
def Pin.check (p : Pin) (raw : Bytes) : Bool :=
  decide (encodeStatement p.statement = some raw ∧ p.role.hash p.statement = some p.digest) &&
  (decodeNativeOKS1 raw).any fun s =>
    decide (s.expected = p.statement.expected) &&
    p.statement.job.any fun b => decide (pinBytes raw = b.consumerPin) &&
      s.job.any fun d => decide (d.consumerPin = b.consumerPin ∧ d.root = b.root)

structure Bound (p : Pin) (raw : Bytes) : Prop where
  exactBytes : encodeStatement p.statement = some raw
  digest : p.role.hash p.statement = some p.digest
  literal : ∃ s b, decodeNativeOKS1 raw = some s ∧ s.expected = p.statement.expected ∧
    p.statement.job = some b ∧ s.job = some b ∧ pinBytes raw = b.consumerPin

variable {p : Pin} {raw : Bytes}

theorem binding (h : p.check raw) : Bound p raw := by
  obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨literal,key⟩ := of_decide_eq_true eq
  obtain ⟨s,read,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨subject,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨b,built,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨pin,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨d,job,same⟩ := (Option.any_eq_true ..).mp h
  have sub := of_decide_eq_true subject
  have expected := (NativeStatement.job_subject job).trans
    (sub.trans (NativeStatement.job_subject built).symm)
  obtain ⟨x,y⟩ := of_decide_eq_true same
  have equal : d = b := by cases b; cases d; congr
  exact ⟨literal,key,s,b,read,sub,built,equal ▸ job,of_decide_eq_true pin⟩

theorem mutated (bad : encodeStatement p.statement ≠ some raw) : p.check raw = false :=
  Bool.eq_false_iff.mpr fun ok => bad (binding ok).exactBytes

theorem substituted {b : JobAdapter.ByteJob} (job : p.statement.job = some b)
    (wrong : pinBytes raw ≠ b.consumerPin) : p.check raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,other,_,same⟩ := (binding ok).literal
  cases Option.some.inj (job.symm.trans other)
  exact wrong same

theorem wrong_digest (bad : p.role.hash p.statement ≠ some p.digest) : p.check raw = false :=
  Bool.eq_false_iff.mpr fun ok => bad (binding ok).digest

end OathKernel.Replay
