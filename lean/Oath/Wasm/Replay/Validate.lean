import Oath.Wasm.Replay.Structural
import Oath.Wasm.Replay.Pin

/- A cache hit supplies the same files and receipts as fresh delivery.
   The checker recomputes all measurements and compares the full pin.
   In particular the digest function need not be injective. -/
namespace Oath.Wasm.Replay
open Ground
open GroundGate (Key Route Digest)
open LLVM.Fallback (Subject)
set_option backward.match.sparseCases false

def Pin.offer (p : Pin) : LLVM.Fallback.Offer := fun _ =>
  match p.route with
  | .llvm => some (p.file,none)
  | .structural => p.declined.map (·,none)

def Pin.sent (p : Pin) : List Key := if p.route = .structural then [p.key] else []

def Pin.base (p : Pin) : LLVM.Fallback.Lookup := fun k =>
  if k = p.key then some { bytes := p.baseline } else none

-- A sidecar can locate a definition. All bodies, parameter types,
-- services and permissions are recovered independently of this hint.
abbrev Index := Nat × Nat × Nat

def Pin.index (p : Pin) : Option Index := do
  let m ← Wasm.validate p.file
  let f ← m.definition (← m.exported (octets p.symbol))
  return (f.index,f.typeIndex,f.body.ops.length)

def Pin.batch (p : Pin) := String.join (p.links.verified.requests.map fun r =>
  s!"{r.site.definition}.{r.site.block}.{r.site.pc}\n")

def Pin.selection (p : Pin) (kind : String) : Bytes :=
  let fn := if p.source.entry.package.isEmpty then List.intercalate [46] p.source.entry.path else p.name
  let fields := [p.symbol,
    String.intercalate "," (p.widths.map toString),
    if p.route = .llvm then "llvm" else "structural",if p.lock.isSome then "reference" else "safety"]
  octets ("wasm-ground-v1\n" ++ kind ++ "\n") ++ fn ++ [10] ++
    octets (String.join ((fields ++ (p.source.descriptors ++ p.source.sources).map Prod.fst).map (· ++ "\n")))

def Pin.measure (p : Pin) (kind : String) (digest : Digest) : List Bytes :=
  let files := (p.source.descriptors ++ p.source.sources).map Prod.snd
  let spec := match p.lock with
    | none => []
    | some l => [l.snapshot,octets l.hash,l.reference,l.statements]
  ([p.selection kind,p.toolchain,p.installation] ++ files ++ spec ++
    [p.links.verified.original,p.links.verified.candidate,octets p.batch,
     p.links.release.original,p.links.release.candidate,p.baseline,p.file] ++
    p.declined.toList).map digest

def environment (r : Route) (m : Module) :=
  decide (m.start = none ∧ (m.imports = [] ∨
    (r = .structural ∧ m.imports = Structural.Heap.imports ∧
      m.types.head? = some (Structural.signatureOf 3)))) &&
  match m.memories with
  | [mem] => decide (0 < mem.lower ∧ (r = .structural → mem.upper = some mem.lower)) &&
    m.exports.any (fun e => decide (e.kind = .memory ∧ e.index = 0))
  | _ => false

def install (k : Key) (r : Route) (bs : Bytes) :=
  decide (k.installation = contract) && (Wasm.validate bs).any fun m =>
    environment r m && k.exports.all fun symbol => ((m.exported (octets symbol)).bind m.definition).isSome

def consumer (p : Pin) (digest : Digest) (checked : Bool) : LLVM.Fallback.Consumer :=
  ⟨fun k => checked && decide (k = p.key),p.base,digest,install⟩

def Pin.stage (p : Pin) (digest : Digest) : LLVM.Fallback.Stage :=
  ⟨[LLVM.Fallback.filename],none,⟨p.route,p.file,digest p.file,p.installation⟩⟩

def publication (s : SourceStage) (read : Reader) (digest : Digest) (p : Pin) (w : Witness) :=
  let gate := sourceGate s read p w
  LLVM.Fallback.publish (consumer p digest gate) p.key p.offer p.sent (p.stage digest)

-- Fold's slice ABI needs a source view adapter. The four current
-- adapters establish word calls only, including for aggregate locals.
def Pin.profile (p : Pin) : Bool :=
  match p.route with
  | .llvm => p.declined.isNone
  | .structural => (LLVM.Fallback.resolve p.key).any fun sub =>
    !Structural.Complete.Fold.signature sub.image sub.symbol

def check (s : SourceStage) (read : Reader) (digest : Digest)
    (p q : Pin) (w : Witness) (hint : Option Index) :=
  decide (q = p) && hint.all (fun i => decide (p.index = some i)) && p.profile &&
    publication s read digest p w

variable {p q : Pin} {s : SourceStage} {read : Reader} {digest : Digest}
  {w : Witness} {hint : Option Index} {kind : String} {receipt : List Bytes}

theorem binding (h : check s read digest p q w hint) :
    q = p ∧ (∀ i, hint = some i → p.index = some i) ∧ check s read digest p q w none := by
  obtain ⟨left,pub⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨left,profile⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨same,idx⟩ := Bool.and_eq_true_iff.mp left
  refine ⟨of_decide_eq_true same,?_,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨same,rfl⟩,profile⟩,pub⟩⟩
  rintro i rfl
  exact of_decide_eq_true idx

structure Delivered (p : Pin) (digest : Digest) (gate : Bool) : Prop where
  ledger : Ledger.deliver (LLVM.Fallback.policy (consumer p digest gate) p.offer)
    [[p.key]] [p.sent] [⟨p.key,true,some (p.stage digest).artifact⟩] = true
  recheck : LLVM.Fallback.recheck p.base p.key p.route p.file
  selected : (LLVM.Fallback.build (consumer p digest gate).source p.base p.key p.offer).output =
    some (p.route,p.file)
  validated : LLVM.Fallback.Refines p.base p.key p.route p.file
  installed : p.installation = contract ∧ install p.key p.route p.file

theorem delivered (h : publication s read digest p w) :
    sourceGate s read p w ∧ Delivered p digest (sourceGate s read p w) := by
  obtain ⟨_,_,recheck,yes,selected,sound,ok,_⟩ := LLVM.Fallback.published h
  exact ⟨(Bool.and_eq_true_iff.mp yes).1,(Bool.and_eq_true_iff.mp h).2,recheck,selected,sound,
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,ok⟩

def Target (a : Meaning) (p : Pin) (d : Image) :=
  match p.route with
  | .llvm => Optimized a d (octets p.symbol) p.widths p.file
  | .structural => Lowered a d (octets p.symbol) p.widths p.file

theorem target {sub : Subject} {a : Meaning}
    (found : LLVM.Fallback.resolve p.key = some sub) (b : LLVM.Fallback.Bound p.key sub)
    (sig : Signature sub.image sub.symbol p.widths)
    (runs : Ground.Refines a (bir p.widths sub.image.entry sub.image.image.code))
    (profile : p.profile) (ok : LLVM.Fallback.recheck p.base p.key p.route p.file) :
    Target a p sub.image := by
  have symbol : sub.symbol = octets p.symbol := congrArg octets (List.cons.inj b.exports).1.symm
  unfold Target
  rw [← symbol]
  unfold Pin.profile at profile
  unfold LLVM.Fallback.recheck at ok
  cases r : p.route <;> rw [r] at ok profile
  · simp only [LLVM.Fallback.fast,found,Option.any_some,Pin.base,ite_true] at ok
    obtain ⟨_,_,h⟩ := (Option.any_eq_true ..).mp ok
    exact optimized sig b.decoded runs (Bool.and_eq_true_iff.mp h).2
  · rw [found,Option.any_some] at profile
    obtain ⟨⟨_,method⟩,_,pass⟩ := (Option.any_eq_true ..).mp ok
    rw [LLVM.Fallback.structural,found,Option.any_some] at pass
    refine lowered sig b.decoded runs (method := method) ?_ pass
    rintro rfl
    have yes := (Structural.Complete.Fold.correspondence pass).1
    exact Bool.false_ne_true (by rw [yes] at profile; exact profile)

structure Refinement (p : Pin) (d : Image) (a : Meaning) : Prop where
  paths : Ground.Refines a (bir p.widths d.entry d.image.code)
  execution : Target a p d

theorem end_to_end (ok : check s read digest p q w hint) :
    q = p ∧ Delivered p digest (sourceGate s read p w) ∧
    ∃ m b d src web, SourceProof s read p w m b d src web ∧
      Refinement p d src ∧ Refinement p d web := by
  obtain ⟨left,pub⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,profile⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨gate,done⟩ := delivered pub
  obtain ⟨m,b,d,src,web,proof⟩ := validated gate
  obtain ⟨sub,found,bound,_⟩ := done.validated
  have file : sub.bir = p.links.release.candidate :=
    congrArg (fun l : GroundGate.Leaf => l.release.candidate) (List.cons.inj bound.leaves).1.symm
  have symbol : sub.symbol = octets p.symbol := congrArg octets (List.cons.inj bound.exports).1.symm
  have same := bound.decoded
  rw [file,proof.square.final] at same
  cases same
  have result {a} (h : Ground.Refines a (bir p.widths b.entry b.image.code)) :
      Refinement p sub.image a := by
    have runs := h.trans proof.square.second
    exact ⟨runs,target found bound (by rw [symbol]; exact proof.square.output) runs profile done.recheck⟩
  exact ⟨(binding ok).1,done,m,b,_,src,web,proof,
    result (proof.hostPaths.trans proof.square.first),result proof.webPaths⟩

def replay (kind : String) (read : Reader) (digest : Digest)
    (p q : Pin) (w : Witness) (receipt : List Bytes) (hint : Option Index) :=
  decide (receipt = p.measure kind digest) &&
    (stage kind).any fun s => check s read digest p q w hint

theorem replayed (ok : replay kind read digest p q w receipt hint) :
    receipt = p.measure kind digest ∧ q = p ∧
      (∀ i, hint = some i → p.index = some i) ∧ replay kind read digest p q w receipt none ∧
    ∃ s, stage kind = some s ∧ Delivered p digest (sourceGate s read p w) ∧
    ∃ m b d src web, SourceProof s read p w m b d src web ∧
      Refinement p d src ∧ Refinement p d web := by
  obtain ⟨hash,more⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,get,pass⟩ := (Option.any_eq_true ..).mp more
  obtain ⟨same,info,without⟩ := binding pass
  exact ⟨of_decide_eq_true hash,same,info,
    Bool.and_eq_true_iff.mpr ⟨hash,(Option.any_eq_true ..).mpr ⟨s,get,without⟩⟩,
    s,get,(end_to_end pass).2⟩

end Oath.Wasm.Replay
