import Oath.X64.Replay.Domain
import Oath.BIR.NativeReference

/- The consumer chooses the entire public input before replay, including
   the original statements, the compiler profile and both ordered batches.
   The proof frame and flow certificates may come from an untrusted cache. -/
namespace Oath.X64.Replay
open Oath.BIR.Generic
set_option backward.match.sparseCases false

def octets (s : String) := (ascii s).map UInt8.toNat

structure Lock where
  snapshot : List Nat
  hash : String
  statements : List Nat
  reference : List Nat
  input : BIR.Ty
  result : BIR.Ty
  interval : BIR.Reference.Interval
  witness : Nat
  deriving DecidableEq

-- The key includes the complete reference image. Read its own entry,
-- independently of the package that implements the locked function.
def Lock.referenceName (l : Lock) : List Nat :=
  ((V31.decodeModule l.reference).bind fun m => m.names.lookup m.entry).getD []

def Lock.request (l : Lock) (name : List Nat) : BIR.Reference.Request :=
  ⟨l.referenceName,name,l.input,l.result,l.interval,l.witness⟩

-- The hash adapter sees only the consumer's selection and reference.
-- In particular, changing the proof cannot change the reconstructed hash.
abbrev Reader := BIR.NativeReference.Reader

inductive Witness where
  | safety (plans : Safety.Plans)
  | graph (proof : List Nat)

def Witness.plans : Witness → Option Safety.Plans
  | .safety p => some p
  | .graph _ => none

structure Pin where
  source : Oath.Source.Selection
  manifest : List Nat
  symbol : String
  widths : List Nat
  toolchain : List Nat
  lock : Option Lock
  links : Links
  installation : List Nat
  route : Ground.GroundGate.Route
  file : Bytes
  declined : Option Bytes := none
  deriving DecidableEq

def Pin.name (p : Pin) := Oath.Source.Scalar.linkedName p.source.entry
def Pin.entry (p : Pin) := match p.route with
  | .llvm => ascii p.symbol
  | .structural => Structural.DSO.name

private def frame (b : List Nat) := b.length :: b

def Pin.key (p : Pin) : Ground.GroundGate.Key :=
  let spec := match p.lock with
    | none => [0]
    | some l => 1 :: [l.snapshot,octets l.hash,l.statements,l.reference].flatMap frame
  let files := p.source.descriptors ++ p.source.sources
  let files := if p.manifest.isEmpty then files else ("package.blood",p.manifest) :: files
  ⟨Ground.GroundGate.linux,p.installation,p.toolchain,files,[p.symbol],
    [⟨p.name,spec,p.symbol,p.links.verified,p.links.release⟩]⟩

def contract := octets
  "Linux x86-64 ELF64 ET_DYN; SysV; MXCSR=1f80; executable text; disjoint stack and TLS; blood_last_trap_code; LLVM=_setjmp; structural=blood_entry; contracted services"

def compiler := octets
  "Blood 0.0.30 c28f09053cb2fdabfd3bd6ee6aa8222ad3614309; BIR v33; x86_64-unknown-linux-gnu; cdylib; release -O3; no LTO"

def authority (read : Reader) (p : Pin) (w : Witness) :=
  match p.lock,w with
  | none,.safety _ => true
  | some l,.graph proof =>
    !l.snapshot.isEmpty && !l.statements.isEmpty && !l.hash.isEmpty &&
    decide (l.hash = read (l.request p.name) l.reference) &&
    BIR.NativeReference.check (l.request p.name) l.reference p.links.verified.original l.statements proof
  | _,_ => false

def Authorized (read : Reader) (p : Pin) (w : Witness) : Prop :=
  let v := p.links.verified
  match p.lock,w with
  | none,.safety _ => ∃ m f, Safety.Bound p.name v.original v.candidate v.requests m f ∧
      ∀ x, Keeps (Wide m.image.code) (Safety.AllGuards f) (start m.entry p.widths x)
  | some l,.graph proof => l.hash = read (l.request p.name) l.reference ∧
      BIR.NativeReference.Verified (l.request p.name) l.reference v.original l.statements proof
  | _,_ => False

variable {read : Reader}

theorem authorized {p : Pin} (ok : authority read p w = true)
    (edits : permits p.name p.widths p.links.verified w.plans = true) : Authorized read p w := by
  unfold Authorized authority at *
  cases l : p.lock <;> cases w <;> rw [l] at ok <;> try contradiction
  · obtain ⟨valid,ty⟩ := Bool.and_eq_true_iff.mp edits
    obtain ⟨m,f,b⟩ := Safety.bound valid
    rw [b.original,Option.bind_some,b.frame,Option.any_some] at ty
    refine ⟨m,f,b,fun x => ?_⟩
    rw [← b.subject.2.1,← b.subject.2.2]
    exact b.complete.root (w := world) (arguments ty x)
  · obtain ⟨head,pass⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp head).2,BIR.NativeReference.verified _ pass⟩

def sourceGate (s : SourceStage) (read : Reader) (p : Pin) (w : Witness) :=
  decide (p.source.target = .linux64 ∧ p.toolchain = compiler) &&
  s.check p.source p.links.verified.original p.widths &&
  p.links.valid p.name (octets p.symbol) p.widths w.plans &&
  authority read p w

structure SourceProof (s : SourceStage) (read : Reader) (p : Pin) (w : Witness)
    (m d : V31.Module) (a : Model) : Prop where
  frozen : p.source.target = .linux64 ∧ p.toolchain = compiler
  authorization : Authorized read p w
  denotes : s.denotes p.source m a
  simulation : Simulation m p.widths a
  square : Square p.links p.widths m d

theorem validated (h : sourceGate s read p w = true) : ∃ m d a, SourceProof s read p w m d a := by
  obtain ⟨tests,auth⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨first,links⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨profile,source⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨m,d,sq⟩ := square links
  obtain ⟨a,model,sim⟩ := s.sound source sq.original
  exact ⟨m,d,a,of_decide_eq_true profile,authorized auth (Bool.and_eq_true_iff.mp links).1,
    model,sim,sq⟩

end Oath.X64.Replay
