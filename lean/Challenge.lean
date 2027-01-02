import OathKernel.Kernel
import OathKernel.Replay
import Oath.BIR.Generic.SafetySound
import Oath.Source.Compose
import Oath.Ground.Ledger
import Oath.Ground.Obligations
import Oath.Wasm.Replay.Source
import Oath.X64.Replay.Source

/- Consumer statements for `lean --run Checks/AcceptanceComparator.lean`.
   Each type here is a consumer statement. Solution derives its types
   independently from the imported proofs. -/
namespace Acceptance

section
open OathKernel GraphCheck Native

theorem kernel : ∀ {b z : Nat} {pin cert : Bytes}, run b pin cert = some z →
    ∃ a q, request pin = some a ∧ openProof pin cert = some q ∧ Scoped a ∧
      (∀ ω, ∃ d, Model ω a.nodes d) ∧ Checked a q z := @OathKernel.sound

theorem graph : ∀ {pin proof : Bytes} {budget : Nat} {e : Evidence},
    checkGraph budget pin proof = some e →
    Decoded budget pin proof e ∧ Verified budget e.plan.parts e.proofs e.state ∧
      e.state.batch.ticks ≤ budget ∧ budget ≤ workCap ∧ e.residual.Nodup ∧
      (∀ a, a ∈ e.residual ↔ Exposed e.reg.net e.root a) ∧
      ∀ η, Holds e.reg e.root η → Claim e.last.frame.publicRows η := @graph_sound

theorem closed_graph : ∀ {pin proof : Bytes} {budget : Nat} {e : Evidence},
    checkGraph budget pin proof = some e → e.residual = [] →
    ∀ η, Claim e.last.frame.publicRows η := @graph_closed

theorem statement : ∀ {raw : Bytes} {s : NativeStatement}, decodeNativeOKS1 raw = some s →
    raw.take 6 = nativeHeader ∧ Cert.descriptor s.expected [] = descriptorBytes raw ∧
    ∃ b, s.job = some b ∧ b.expected = s.expected ∧ b.consumerPin = pinBytes raw :=
  @decodeNativeOKS1_canonical

theorem okp1 : ∀ {S : Type} {j : Job S} {s : NativeStatement} {actual : Subject}
    {budget : Nat} {raw : Bytes} {e : Evidence}, s.job = some (JobAdapter.describe j) →
    Small j.root → j.Admission → j.Coverage → j.Adequacy →
    replayNativeOKP1 s actual budget raw = some e → ∀ start, j.goal start :=
  @native_okp1_consumer_sound

theorem okc1 : ∀ {S : Type} {j : Job S} {s : NativeStatement} {actual : Subject}
    {budget : Nat} {raw : Bytes} {r : Cert.Report}, s.job = some (JobAdapter.describe j) →
    Small j.root → j.Admission → j.Coverage → j.Adequacy →
    replayNativeOKC1 s actual budget raw = some r → ∀ start, j.goal start :=
  @native_okc1_consumer_sound

end

section
open OathKernel Adequacy Oath.BIR.Generic

theorem scalar_contract : ∀ {source : Option Bytes} {c : Scalar.Contract} {p : Program} {r : Replay},
    checkContract c p source r = true → ∃ a, ContractResult c p source r a :=
  @native_checked_contract

theorem scalar_bounded : ∀ {c : BoundedClaim} {p : Program} {r : Replay},
    c.check p r = true → ∃ a, c.Adequate p r a := @native_checked_bounded

theorem reference : ∀ {c : Oath.BIR.Reference.Request} {p q : Program} {r : Replay},
    Comparison.check c p q r = true → ∃ a b, Comparison.Result c p q r a b :=
  @native_checked_reference

theorem pinned_spec : ∀ {expected : Bytes} {s : Specification} {p : Program} {r : Replay},
    s.check p expected r = true → expected = Cert.digest (Cert.descriptor r.actual []) ∧
      r.actual = s.subject p ∧ s.Adequate p r := @native_checked_specification

end

section
open OathKernel LoopsAdequacy Oath.BIR.Generic

theorem loop_contract : ∀ {src : Image} {p : V31.Module} {budget : Nat} {request : Selection}
    {actual : Subject} {c : Scalar.Contract} {depth : Scalar.Inputs → Nat}
    {plan : Loops.Plan} {path : Loops.Path}, ContractProof src p (.loop plan path) budget c depth →
    Replay .loop (subject .loop request src) actual →
    actual = subject .loop request src ∧ V31.decodeModule src.bytes = some p ∧
      Loops.layout p c.name = some plan ∧ c.Adequate p plan.signature := @native_loop_contract

theorem recursive_contract : ∀ {src : Image} {p : V31.Module} {budget : Nat}
    {plan : Recursion.Plan} {b : Recursion.Body} {request : Selection} {actual : Subject}
    {c : Scalar.Contract} {depth : Scalar.Inputs → Nat}, ContractProof src p (.calls plan b) budget c depth →
    Replay .calls (subject .calls request src) actual →
    actual = subject .calls request src ∧ V31.decodeModule src.bytes = some p ∧
      Recursion.layout p c.name = some plan ∧ c.Adequate p plan.signature := @native_recursive_contract

theorem immutable : ∀ {src : Image} {p : Immutable.Image} {r : Immutable.Request}
    {a : Immutable.Callee} {b : Immutable.Body} {s : View.Spec} {left : Immutable.Inputs → Nat}
    {actual : Subject}, View.Proof src r p a b s left →
    Replay .views (subject .views s.selection src) actual →
    actual = subject .views s.selection src ∧ Immutable.decode src.bytes = some p ∧
      View.Adequate s r p := @native_immutable

end

section
open OathKernel OathKernel.Replay.Counter Oath.BIR.Generic
variable {q : OathKernel.Replay.Counter.Request} {raw : Bytes}

theorem counterexample : OathKernel.Replay.Counter.check q raw = true →
    ∃ h m i r, Inspected q raw h m i r ∧ q.domain q.inputs = true ∧
      (∃ e, Execution m.image.code i e) ∧ ¬ ∃ e, Execution m.image.code i e ∧ Satisfies q e :=
  refutation

theorem ocv1 : OathKernel.Replay.Counter.check q raw = true → q.format = .contract →
    ∃ h m i r, Inspected q raw h m i r ∧ ¬ Scalar.Total m.image.code i := contract_refuted

theorem ocv2 {ts : List Oath.BIR.Ty} {result : Oath.BIR.Ty} {n : Nat} :
    OathKernel.Replay.Counter.check q raw = true → q.format = .scalar ts result →
    q.value q.inputs = some n →
    ∃ h m l r, Inspected q raw h m
      (Scalar.start l (Scalar.values (q.inputs.map Immutable.Arg.value)) .frozen) r ∧
      Scalar.layout m q.image.name = some l ∧
      ¬ Execution m.image.code (Scalar.start l (Scalar.values (q.inputs.map Immutable.Arg.value)) .frozen)
        (.returned (.word n)) := scalar_refuted

theorem ocv3 {s : LoopsAdequacy.View.Spec} : OathKernel.Replay.Counter.check q raw = true →
    q.format = .views s.result → s.required q.inputs →
    (∀ n, s.post q.inputs n → ∀ a, q.value q.inputs = some a → n = a) →
    LoopsAdequacy.View.Rejected s q.image := views_refuted

end

open Oath Ground GroundGate
section
open BIR.Generic

theorem safety : ∀ {p : Safety.FrameCode} {pl : Safety.Plan} {s : State}
    {targets : List Site} {w : World}, Safety.check p targets pl = true →
    p.Input s w.memory → Safe p.code targets (.run s,w) := @Safety.sound

theorem batch : ∀ {policy : Option Policy} {rs : List Batch.Request}
    {roots : Config → Prop} {src dst : List Nat}, Batch.validate rs src dst = true →
    (∀ p, V31.decode src = some p → Batch.Exact p rs src dst → Batch.Covers p.code rs roots policy) →
    ∃ p q, V31.decode src = some p ∧ V31.decode dst = some q ∧ Batch.Exact p rs src dst ∧
      q = Batch.candidate p rs ∧ ∀ e, roots e →
        Equivalent p.code q.code e ∧ EquivalentWide p.code q.code e policy :=
  @Batch.sound

open BIR.Opt.Release in
theorem release : ∀ {allow : Policy} {r : Roster} {rs : List Batch.Request} {domain : Domain}
    {hash : Measure} {pin : Receipt} {host src dst before after : BIR.Opt.Release.Bytes},
    Uses domain.arch allow → check hash pin r host domain.arch rs src dst before after = true →
    (∀ p, V31.decode src = some p → Batch.Exact p rs src dst →
      Coverage domain allow r.exports rs p.code) →
    measure hash domain.arch before after = pin ∧ pin.valid = true ∧
      ∃ a b c d, Correspondence domain allow r rs host src dst before after a b c d :=
  @BIR.Opt.Release.batch_sound

end

-- A common middle subject, preservation of the input domain and coverage.
theorem compose : ∀ {A B C E F : Type} {v : Check A B E} {w : Check B C F}
    {p : Build A B} {q : Build B C} {r : Build A C},
    Upon (Accepted v) p → Upon (Accepted w) q → (∀ x y z, p x y → q y z → r x z) →
    Upon (Accepted (link v w)) r := @Ground.compose

theorem stages : ∀ {A B C I O E F : Type} {v : Check A B E} {w : Check B C F}
    {a : A → Spec I O} {b : B → Spec I O} {c : C → Spec I O},
    Upon (Accepted v) (fun x y => Refines (a x) (b y)) →
    Upon (Accepted w) (fun y z => Refines (b y) (c z)) →
    Upon (Accepted (link v w)) (fun x z => Refines (a x) (c z)) := @Ground.stages

theorem compose_all : ∀ {A B C E F : Type} {v : Check A B E} {w : Check B C F}
    {p : Build A B} {q : Build B C}, Upon p (Accepted v) → Upon q (Accepted w) →
    Upon (chain p q) (Accepted (link v w)) := @Ground.composeAll

theorem grounding : ∀ {Hint I O : Type} {b : Backend Hint I O},
    (∀ k, b.authorized k → ready k = true → ∀ r out h,
      b.validate k r out h = true → Corresponds b k out) → Soundness b := @GroundGate.sound

open HiddenLowering in
theorem hidden : ∀ {H : Sort u_1} (check : GroundGate.Bytes → H → Bool) (word : Nat),
    (∀ n h, check (lower n) h = true → read n word = some word) →
    ∀ hint, check (lower 1) hint = false := @HiddenSidecar.uniform

section
open Source.Compose

theorem source : Upon (Accepted stage) Original := sound
theorem source_coverage : Upon Supported (Accepted stage) := coverage
theorem source_release : ∀ {pair : Pair} {roots : BIR.Generic.Config → Prop} {s : Source.Selection},
    Source.Compose.release s pair = true → Guards pair roots → Released pair roots s pair.candidate :=
  @release_sound
theorem no_hint : ∀ s wire b rest, stage s wire (b::rest) = false := Source.Compose.hidden

end

section
open Wasm.LLVM.Fallback

theorem wasm_llvm : ∀ {base : Lookup} (k : Key) (bs : Wasm.Bytes) (h : Option Wasm.LLVM.Sidecar),
    fast base k bs h = true → Wasm.LLVM.Fallback.Refines base k .llvm bs := @fast_sound
theorem wasm_structural : ∀ {base : Lookup} (k : Key) (bs : Wasm.Bytes) (m : Method),
    structural k bs m = true → Wasm.LLVM.Fallback.Refines base k .structural bs := @structural_sound
theorem wasm_fallback : ∀ {source : SourceGate} {k : Key} {offer : Offer} {r : Route}
    {bs : Wasm.Bytes} {base : Lookup}, (build source base k offer).output = some (r,bs) →
    source k = true ∧ Wasm.LLVM.Fallback.Refines base k r bs ∧
      (GroundFallback.due (driver source base) k offer = true →
        r = .structural ∧ ∃ m, emit k = some (bs,m) ∧ structural k bs m = true) :=
  @publication

end

section
open Wasm.Replay

theorem wasm_adapter : ∀ {s : Source.Selection} {wire ws : Wasm.Bytes} {m : BIR.Generic.V31.Module},
    checkCompose s wire ws = true → BIR.Generic.V31.decodeModule wire = some m →
    Source.Compose.stage s wire [] = true ∧
      ∃ a, Composed s m ws a ∧ Ground.Refines a (bir ws m.entry m.image.code) := @composed_sound

open OathKernel.Replay.Ground OathKernel.Replay.Ground.Wasm OathKernel.Adequacy
variable {p q : Pin} {a : Replay} {file : OathKernel.Bytes}

theorem wasm_consumer : replay p q a file = true → Authority p q a file := binding

theorem wasm_replay : replay p q a file = true → Authority p q a file ∧ p.web = true ∧
    Oath.Wasm.LLVM.Fallback.Refines (base p) p.key p.route (octets file) ∧
    install p.key p.route (octets file) = true ∧
    ∃ sub, Oath.Wasm.LLVM.Fallback.resolve p.key = some sub ∧ sub.bir = p.source.bytes ∧
      Signature sub.image sub.symbol p.widths ∧ Target p file sub := replayed

end

section
open X64.LLVM.Fallback

theorem native_llvm : ∀ (k : Key) (elf : X64.Bytes) (h : Option X64.LLVM.Hint),
    fast k elf h = true → X64.LLVM.Fallback.Refines k .llvm elf := fast_sound
theorem native_structural : ∀ (k : Key) (elf : X64.Bytes) (h : Unit),
    structural k elf h = true → X64.LLVM.Fallback.Refines k .structural elf := structural_sound
theorem native_fallback : ∀ {source : SourceGate} {k : Key} {offer : Offer} {r : Route}
    {elf : X64.Bytes}, (build source k offer).output = some (r,elf) →
    source k = true ∧ X64.LLVM.Fallback.Refines k r elf ∧
      (GroundFallback.due (driver source) k offer = true →
        r = .structural ∧ emit k = some (elf,()) ∧ structural k elf () = true) :=
  @publication

end

section
open X64.Replay

theorem adapter : ∀ {s : Source.Selection} {wire ws : List Nat} {m : BIR.Generic.V31.Module},
    checkCompose s wire ws = true → BIR.Generic.V31.decodeModule wire = some m →
    Source.Compose.stage s wire [] = true ∧ ∃ a, Composed s m a ∧ Simulation m ws a :=
  @composed_sound

open OathKernel.Replay.Ground OathKernel.Replay.Ground.X64
variable {p q : Pin} {a : OathKernel.Adequacy.Replay} {file : OathKernel.Bytes}

theorem consumer : replay p q a file = true → Authority p q a file := binding

theorem native_replay : replay p q a file = true → Authority p q a file ∧ p.web = false ∧
    Oath.X64.LLVM.Fallback.Refines p.key p.route file.toArray ∧ install p.key p.route file.toArray = true ∧
    ∃ sub, Oath.X64.LLVM.Fallback.resolve p.key = some sub ∧ sub.bir = p.source.bytes ∧
      Signature sub.image sub.symbol sub.image.entry p.widths ∧ Target p file sub := replayed

end

section
open Ledger
variable {File Hint Proof : Type} {p : Policy File Hint Proof}
  {f s : Batches} {log : List (Row File)} {k : Key}

theorem ordered : Audit p f s log → s.flatten = f.flatten.filter (declines p) ∧
    s.flatten.Nodup ∧ log.map Row.key = f.flatten := exactInput
theorem duplicate {u v w : List Key} :
    s.flatten = u ++ k :: (v ++ k :: w) → ¬Audit p f s log := Ledger.duplicate
theorem required : Audit p f s log → Complete log → k ∈ f.flatten → p.driver.source k = true →
    ∃ out, Row.mk k true (some out) ∈ log := Ledger.required
theorem delivered [DecidableEq File] {G : Key → Route → File → Prop} :
    (∀ k b h, p.driver.fast k b h = true → G k .llvm b) →
    (∀ k b h, p.driver.structural k b h = true → G k .structural b) →
    Ledger.deliver p f s log = true → k ∈ f.flatten →
    ∃ out, Row.mk k true (some out) ∈ log ∧ p.driver.source k = true ∧
      (GroundFallback.route p.driver k p.offer).output = some (out.route,out.file) ∧
      G k out.route out.file ∧ p.install k out.route out.file = true ∧
      out.digest = p.digest out.file ∧ out.installation = k.installation := Ledger.delivered

end
end Acceptance
