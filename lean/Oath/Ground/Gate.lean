import Oath.BIR.Generic.WideEdits

/- The consumer supplies the ordered closure and the authorization for
   each unit. A completion can repeat that selection, never extend it.
   Keep the bytes alongside fingerprints: no injectivity assumption. -/
namespace Oath.Ground.GroundGate
open BIR.Generic

abbrev Bytes := List Nat

inductive Kind where
  | wasmModule | sharedObject | executable | archive
  deriving DecidableEq

structure Profile where
  triple : String
  kind : Kind
  release : Bool
  lto : Bool
  mixed : Bool
  deriving DecidableEq

def wasm : Profile := ⟨"wasm32-unknown-unknown", .wasmModule, true, false, false⟩
def linux : Profile := ⟨"x86_64-unknown-linux-gnu", .sharedObject, true, false, false⟩

def supported (p : Profile) : Bool := decide (p = wasm ∨ p = linux)

theorem profiles {p} : supported p = true ↔ p = wasm ∨ p = linux :=
  decide_eq_true_iff

deriving instance DecidableEq for Batch.Request

structure Pair where
  original : Bytes
  candidate : Bytes
  requests : List Batch.Request
  deriving DecidableEq

structure Leaf where
  unit : Bytes
  specification : Bytes
  verificationTarget : String
  verified : Pair
  release : Pair
  deriving DecidableEq

structure Key where
  profile : Profile
  installation : Bytes
  toolchain : Bytes
  sources : List (String × Bytes)
  exports : List String
  leaves : List Leaf
  deriving DecidableEq

inductive Role where
  | baseline | optimized
  deriving DecidableEq

inductive Route where
  | llvm | structural
  deriving DecidableEq

structure Artifact where
  role : Role
  bytes : Bytes
  digest : Bytes
  deriving DecidableEq

-- A release digest belongs to one target and one ordered unit. Keep the
-- before and after slots separate even when there were no eliminations.
structure Release where
  target : String
  unit : Bytes
  before : Bytes
  after : Bytes
  deriving DecidableEq

structure Completion where
  subject : Key
  releases : List Release
  route : Route
  baseline : Artifact
  artifact : Artifact
  deriving DecidableEq

abbrev Digest := Bytes → Bytes

def releases (hash : Digest) (k : Key) : List Release :=
  k.leaves.map fun l => ⟨k.profile.triple, l.unit, hash l.release.original, hash l.release.candidate⟩

def complete (hash : Digest) (k : Key) (r : Route) (base out : Bytes) : Completion :=
  ⟨k, releases hash k, r, ⟨.baseline, base, hash base⟩, ⟨.optimized, out, hash out⟩⟩

def ready (k : Key) : Bool :=
  supported k.profile && !k.leaves.isEmpty && !k.exports.isEmpty && !k.sources.isEmpty &&
    decide (k.leaves.map Leaf.unit).Nodup

-- The route and both images come from the actual emission. This is a
-- binding check only; it cannot confer a translation verdict.
def join (hash : Digest) (k : Key) (r : Route) (base out : Bytes) (c : Completion) : Bool :=
  ready k && decide (c = complete hash k r base out)

variable {hash : Digest} {k : Key} {r : Route} {base out : Bytes} {c : Completion}

theorem joined : join hash k r base out c = true ↔
    ready k = true ∧ c = complete hash k r base out := by
  simp only [join, Bool.and_eq_true_iff, decide_eq_true_eq]

theorem binding (h : join hash k r base out c = true) :
    supported k.profile = true ∧ c.subject = k ∧ c.releases = releases hash k ∧
    c.route = r ∧ c.baseline = ⟨.baseline, base, hash base⟩ ∧
    c.artifact = ⟨.optimized, out, hash out⟩ := by
  obtain ⟨ok,rfl⟩ := joined.mp h
  simp only [ready, Bool.and_eq_true_iff] at ok
  exact ⟨ok.1.1.1.1,rfl,rfl,rfl,rfl,rfl⟩

-- Both checks are on the consumer's originals, including the relocated
-- physical fields. Their entry domains can differ. The frontend and
-- release correspondence obligations remain separate.
def Authorized (p : Pair) (roots : Config → Prop) : Prop :=
  Batch.validate p.requests p.original p.candidate = true ∧
  ∀ m, V31.decode p.original = some m →
    Batch.Exact m p.requests p.original p.candidate → Batch.Covers m.code p.requests roots

def Preserved (p : Pair) (roots : Config → Prop) : Prop :=
  ∃ m n, V31.decode p.original = some m ∧ V31.decode p.candidate = some n ∧
    Batch.Exact m p.requests p.original p.candidate ∧ n = Batch.candidate m p.requests ∧
    ∀ e, roots e → Equivalent m.code n.code e ∧ EquivalentWide m.code n.code e none

theorem batches {host target : Leaf → Config → Prop}
    (checked : ∀ l ∈ k.leaves, Authorized l.verified (host l) ∧ Authorized l.release (target l))
    (h : join hash k r base out c = true) :
    ∀ l ∈ c.subject.leaves, Preserved l.verified (host l) ∧ Preserved l.release (target l) := by
  rw [(binding h).2.1]
  intro l mem
  obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := checked l mem
  exact ⟨Batch.sound a b, Batch.sound d e⟩

end Oath.Ground.GroundGate
