import Oath.Wasm.Replay.Batch
import Oath.Wasm.LLVM.Fallback.Build
import Oath.BIR.Generic.Binding
import Oath.Ground.Hidden

/- The lock reader and hash implementation belong to the consumer.
   The standalone reader checks the graph from the fixed signature on
   every invocation. Only the resulting constructive checker interface
   crosses this boundary. Producer evidence cannot change the selection. -/
namespace Oath.Wasm.Replay
open BIR.Generic
open Ground
set_option backward.match.sparseCases false

def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

structure Lock where
  snapshot : Bytes
  hash : String
  statements : Bytes
  reference : Bytes
  input : BIR.Ty
  result : BIR.Ty
  interval : BIR.Reference.Interval
  witness : Nat
  deriving DecidableEq

-- The key includes the complete reference image. Read its own entry,
-- independently of the package that implements the locked function.
def Lock.referenceName (l : Lock) : Bytes :=
  ((V31.decodeModule l.reference).bind fun m => m.names.lookup m.entry).getD []

def Lock.request (l : Lock) (name : Bytes) : BIR.Reference.Request :=
  ⟨l.referenceName,name,l.input,l.result,l.interval,l.witness⟩

def Lock.claim (l : Lock) (fn : Bytes) : Specification :=
  .reference (l.request fn) l.reference

structure CheckedGraph where
  graph : Graph
  statements : Oath.Module
  checked : ∃ d, BIR.Generic.Checked statements d

structure Reader where
  decode : Bytes → Bytes → Option CheckedGraph
  referenceHash : BIR.Reference.Request → Bytes → String

def application (l : Lock) (wire : Bytes) (g : Graph) : Application :=
  ⟨wire,l.reference,if Recursion.Direct.libraries g then 128 else 512,0⟩

inductive Witness where
  | safety (plans : Safety.Plans)
  | graph (proof : Bytes)

structure Pin where
  source : Source.Selection
  symbol : String
  widths : List Nat
  toolchain : Bytes
  lock : Option Lock
  links : Links
  installation : Bytes
  route : GroundGate.Route
  baseline : Bytes
  file : Bytes
  declined : Option Bytes := none
  deriving DecidableEq

def Pin.name (p : Pin) := Source.Scalar.linkedName p.source.entry
def Pin.web (p : Pin) := {p.source with target := Source.Target.wasm32}

def compiler := octets
  "Blood 0.0.30 c28f09053cb2fdabfd3bd6ee6aa8222ad3614309; BIR v33; wasm32-unknown-unknown; cdylib; release -O3; no LTO"

-- Only clean LLVM calls are authorized: no stack reservation, allocator
-- or physical trap identifier may be supplied by a sidecar. Structural
-- service calls require Heap.Contract and retain explicit denial.
def contract := octets
  "wasm32; fresh private memory; LLVM native words, no writable reservation or trap channel; structural i64 words, trap record [0,16), discard poisoned instance; allocator Heap.Contract, exhaustion observable"

private def frame (b : Bytes) := b.length :: b

def Pin.key (p : Pin) : GroundGate.Key :=
  let spec := match p.lock with
    | none => [0]
    | some l => 1 :: [l.snapshot,octets l.hash,l.statements,l.reference].flatMap frame
  let descriptors := p.source.descriptors.flatMap fun (path,b) => frame (octets path) ++ frame b
  ⟨GroundGate.wasm,p.installation,p.toolchain,p.source.sources,[p.symbol],
    [⟨p.name,frame descriptors ++ spec,p.symbol,p.links.verified,p.links.release⟩]⟩

def authority (read : Reader) (p : Pin) (w : Witness) :=
  let v := p.links.verified
  match p.lock,w with
  | none,.safety plans => permits p.name p.widths v plans
  | some l,.graph proof =>
    decide (v.requests = [] ∧ p.source.target = Source.Target.linux64 ∧ p.widths = [l.input.width] ∧
      l.snapshot ≠ [] ∧ l.statements ≠ [] ∧ l.hash ≠ "") &&
    (read.decode l.statements proof).any fun (g : CheckedGraph) =>
      let r := l.request p.name
      (l.claim p.name).bind (.direct r) l.hash (read.referenceHash r l.reference)
        (application l v.original g.graph) g.graph g.statements
  | _,_ => false

def Authorized (read : Reader) (p : Pin) (w : Witness) : Prop :=
  let v := p.links.verified
  match p.lock,w with
  | none,.safety plans => permits p.name p.widths v plans ∧ Safe p.name p.widths v
  | some l,.graph proof => v.requests = [] ∧ ∃ g, read.decode l.statements proof = some g ∧
      l.hash = read.referenceHash (l.request p.name) l.reference ∧
      (l.claim p.name).Adequate (application l v.original g.graph)
  | _,_ => False

variable {p : Pin} {read : Reader} {w : Witness} {s : SourceStage}

theorem authorized (h : authority read p w) :
    Authorized read p w ∧ Covered p.widths p.links.verified := by
  unfold Authorized authority at *
  cases l : p.lock <;> cases w <;> rw [l] at h <;> try contradiction
  · exact ⟨⟨h,permitted h⟩,covered (.inr (permitted h))⟩
  · obtain ⟨shape,bound⟩ := Bool.and_eq_true_iff.mp h
    have empty := (of_decide_eq_true shape).1
    obtain ⟨g,found,pass⟩ := (Option.any_eq_true ..).mp bound
    obtain ⟨_,checked⟩ := g.checked
    exact ⟨⟨empty,g,found,(Specification.sound checked pass).2⟩,covered (name := p.name) (.inl empty)⟩

def canonical (p : Pin) := decide (p.toolchain = compiler ∧
  p.source.descriptors = Source.canonical p.source.descriptors ∧
  Source.fromKey p.key p.source.entry p.source.descriptors = some p.web)

def sourceGate (s : SourceStage) (read : Reader) (p : Pin) (w : Witness) :=
  canonical p && authority read p w &&
    s.check p.source p.links.verified.original p.widths &&
    s.check p.web p.links.release.original p.widths &&
    p.links.valid p.source.target (octets p.symbol) p.widths

structure SourceProof (s : SourceStage) (read : Reader) (p : Pin) (w : Witness)
    (a b d : Image) (src web : Meaning) : Prop where
  compilerPin : p.toolchain = compiler
  descriptors : p.source.descriptors = Source.canonical p.source.descriptors
  closure : p.source.sources = Source.canonical p.source.sources
  authorization : Authorized read p w
  original : s.denotes p.source a p.widths src
  release : s.denotes p.web b p.widths web
  square : Square p.links p.source.target (octets p.symbol) p.widths a b d
  hostPaths : Ground.Refines src (bir p.widths a.entry a.image.code)
  webPaths : Ground.Refines web (bir p.widths b.entry b.image.code)

theorem validated (h : sourceGate s read p w) :
    ∃ a b d src web, SourceProof s read p w a b d src web := by
  simp only [sourceGate,canonical,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨tool,files,key⟩,auth⟩,host⟩,target⟩,link⟩ := h
  obtain ⟨proof,edits⟩ := authorized auth
  obtain ⟨a,b,d,sq⟩ := square edits link
  obtain ⟨src,first,run⟩ := s.sound host sq.original
  obtain ⟨web,last,exec⟩ := s.sound target sq.before
  exact ⟨a,b,d,src,web,tool,files,(Source.key_sources key).2.1,proof,first,last,sq,run,exec⟩

end Oath.Wasm.Replay
