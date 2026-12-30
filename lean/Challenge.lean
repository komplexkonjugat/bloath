import Oath

/- Consumer statements for `lean --run Checks/AcceptanceComparator.lean`.
   The proof terms keep this module checkable. Solution derives its types
   independently. Checked is the constructive interface to the core;
   the full graph checker and consistency proofs have a separate audit. -/
namespace Acceptance
open Oath Ground GroundGate

-- Confluence and semantic soundness of the core conversion rule.
theorem reduction : ∀ {D : Defs} {a b c : Term}, Red D a b → Red D a c → Conv D b c :=
  @Red.join

theorem conversion : ∀ {D : Defs} {t A B : Term},
    Model.Has D t A → Conv D A B → Model.Has D t B := @Model.Has.cast

section
open BIR.Generic

theorem core_roots : ∀ {m : Oath.Module} {D : Defs}, Checked m D →
    ∀ {r : Roots}, r.matches m = true → BIR.Library D ∧
      Model.Has D (.glob (m.length - 2)) r.entry ∧ Model.Has D (.glob (m.length - 1)) r.live :=
  @Checked.roots

theorem specification : ∀ {expected actual : String} {m : Oath.Module} {D : Defs}
    {request : Selection} {a : Application} {g : Graph} {s : Specification},
    Checked m D → s.bind request expected actual a g m = true →
      request = s.selection ∧ expected = actual ∧ Specification.Adequate a s :=
  @Specification.sound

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

theorem wasm_consumer : ∀ {p q : Pin} {s : SourceStage} {read : Reader}
    {digest : GroundGate.Digest} {w : Witness} {hint : Option Index},
    check s read digest p q w hint = true → q = p ∧ Delivered p digest (sourceGate s read p w) ∧
    ∃ m b d src web, SourceProof s read p w m b d src web ∧
      Refinement p d src ∧ Refinement p d web := @end_to_end

theorem wasm_replay : ∀ {p q : Pin} {read : Reader} {digest : GroundGate.Digest}
    {w : Witness} {hint : Option Index} {kind : String} {receipt : List Wasm.Bytes},
    replay kind read digest p q w receipt hint = true →
    receipt = p.measure kind digest ∧ q = p ∧
      (∀ i, hint = some i → p.index = some i) ∧ replay kind read digest p q w receipt none = true ∧
    ∃ s, stage kind = some s ∧ Delivered p digest (sourceGate s read p w) ∧
    ∃ m b d src web, SourceProof s read p w m b d src web ∧
      Refinement p d src ∧ Refinement p d web := @replayed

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

theorem consumer : ∀ {read : Reader} {p q : Pin} {s : SourceStage}
    {digest : X64.Replay.Digest} {w : Witness} {hint : Option Index},
    check s read digest p q w hint = true → q = p ∧ Delivered p digest (sourceGate s read p w) ∧
      ∃ m d a, SourceProof s read p w m d a ∧ Refinement p m d a := @end_to_end

theorem native_replay : ∀ {read : Reader} {p q : Pin} {digest : X64.Replay.Digest}
    {w : Witness} {hint : Option Index} {kind : String}, replay kind read digest p q w hint = true →
    ∃ s, stage kind = some s ∧ q = p ∧ Delivered p digest (sourceGate s read p w) ∧
      ∃ m d a, SourceProof s read p w m d a ∧ Refinement p m d a := @replayed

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
