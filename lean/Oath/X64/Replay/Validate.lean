import Oath.X64.Replay.Pin
import Oath.X64.Replay.Optimized
import Oath.X64.Replay.Structural

/- A replay reopens one selected publication. The accepted bytes, route,
   original offered object (if any), and installation are all consumer
   inputs. A failure at this boundary cannot select a different output. -/
namespace Oath.X64.Replay
open Oath.BIR.Generic.V31 (decodeModule)
open Oath.Ground
open GroundGate (Key Route)
open LLVM.Fallback (Subject)
set_option backward.match.sparseCases false

-- Preserve the replay names. The ordinary fallback driver now compiles
-- with shared equality and indexed decoding, including before publication.
abbrev sameExpr := LLVM.sameExpr
theorem sameExpr_eq : LLVM.instDecidableEqExpr = sameExpr := LLVM.sameExpr_eq
abbrev fastShared := LLVM.Fallback.fast
theorem fast_shared : LLVM.Fallback.fast = fastShared := rfl

abbrev Digest := Bytes → List Nat
abbrev Index := List (Nat × Nat)

def Pin.index (p : Pin) : Option Index := do
  let e ← decodeElf p.file p.entry
  return e.boundaries.map (fun b => (b.addr,b.length))

def Pin.offer (p : Pin) : LLVM.Fallback.Offer := fun _ =>
  match p.route with
  | .llvm => some (p.file,none)
  | .structural => p.declined.map (·,none)

def Pin.sent (p : Pin) : List Key := if p.route = .structural then [p.key] else []

def install (k : Key) (_ : Route) (elf : Bytes) :=
  decide (k.installation = contract ∧ elf.extract 0 7 = #[127,69,76,70,2,1,1] ∧
    elf.u16 16 = some 3 ∧ elf.u16 18 = some 62)

def consumer (p : Pin) (digest : Digest) (checked : Bool) : LLVM.Fallback.Consumer :=
  ⟨fun k => checked && decide (k = p.key),digest,install⟩

def Pin.stage (p : Pin) (digest : Digest) : LLVM.Fallback.Stage :=
  ⟨[LLVM.Fallback.filename],none,⟨p.route,p.file,digest p.file,p.installation⟩⟩

def aligned (r : Route) (s : Subject) (id : Nat) (ws : List Nat) :=
  decide (BIR.Opt.Release.exportAt s.image (s.image.entry,s.symbol.map UInt8.toNat) =
    some ⟨id,s.symbol.map UInt8.toNat,params ws 0⟩) &&
  match r with
  | .llvm => true
  | .structural => (Structural.DSO.plan s.image).any fun p =>
      decide (p.program.code = s.image.image.code ∧ p.entry.id = id ∧ p.entry.params = params ws 0)

def Pin.interface (p : Pin) :=
  (decodeModule p.links.verified.original).any fun m =>
    (LLVM.Fallback.resolve p.key).any fun s => aligned p.route s m.entry p.widths

def publication (s : SourceStage) (read : Reader) (digest : Digest) (p : Pin) (w : Witness) :=
  let gate := sourceGate s read p w
  LLVM.Fallback.publish (consumer p digest gate) p.key p.offer p.sent (p.stage digest)

private def matchesPin (pin supplied : Pin) (hint : Option Index) :=
  decide (supplied = pin) && hint.all (fun i => decide (pin.index = some i)) &&
    (decide (pin.route = .structural) || pin.declined.isNone)

def check (s : SourceStage) (read : Reader) (digest : Digest)
    (pin supplied : Pin) (w : Witness) (hint : Option Index := none) :=
  matchesPin pin supplied hint && pin.interface && publication s read digest pin w

variable {read : Reader} {p q : Pin} {s : SourceStage} {digest : Digest}
  {w : Witness} {hint : Option Index} {id : Nat}

theorem binding (h : check s read digest p q w hint = true) :
    q = p ∧ (∀ i, hint = some i → p.index = some i) ∧
      check s read digest p q w none = true := by
  obtain ⟨l,pub⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨l,abi⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨l,route⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨same,idx⟩ := Bool.and_eq_true_iff.mp l
  refine ⟨of_decide_eq_true same,?_,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨same,rfl⟩,route⟩,abi⟩,pub⟩⟩
  rintro i rfl
  exact of_decide_eq_true idx

theorem substituted (diff : q ≠ p) : check s read digest p q w hint = false :=
  Bool.eq_false_iff.mpr fun ok => diff (binding ok).1

theorem bad_index (diff : p.index ≠ some i) : check s read digest p q w (some i) = false :=
  Bool.eq_false_iff.mpr fun ok => diff ((binding ok).2.1 i rfl)

def Native (a : Model) (id : Nat) (ws : List Nat) (sub : Subject) (r : Route) (elf : Bytes) :=
  match r with
  | .llvm => Optimized a sub elf
  | .structural => ∃ plan t, Structural.DSO.Correspondence sub.image elf plan t ∧
      plan.program.code = sub.image.image.code ∧ Shared a id ws plan t

theorem native {sub : Subject}
    (abi : aligned r sub id ws = true)
    (route : match (generalizing := false) r with
      | .llvm => LLVM.Fallback.Optimized sub elf
      | .structural => LLVM.Fallback.Shared sub elf)
    (runs : ∀ x, ReleaseRun a x sub.image.image.code (start id ws x)) :
    Native a id ws sub r elf := by
  obtain ⟨sig,extra⟩ := Bool.and_eq_true_iff.mp abi
  cases r with
  | llvm =>
    have same := of_decide_eq_true sig
    exact optimized route same runs
  | structural =>
    obtain ⟨_,_,plan,t,corr,_⟩ := route
    rw [corr.source.selected,Option.any_some] at extra
    obtain ⟨same,entry,slots⟩ := of_decide_eq_true extra
    exact ⟨plan,t,corr,same,shared corr same (covers entry slots) runs⟩

structure Delivered (p : Pin) (digest : Digest) (gate : Bool) : Prop where
  ledger : Ledger.deliver (LLVM.Fallback.policy (consumer p digest gate) p.offer)
    [[p.key]] [p.sent] [⟨p.key,true,some (p.stage digest).artifact⟩] = true
  selected : (LLVM.Fallback.build (consumer p digest gate).source p.key p.offer).output =
    some (p.route,p.file)
  validated : LLVM.Fallback.Refines p.key p.route p.file
  installed : p.installation = contract ∧ install p.key p.route p.file = true

theorem delivered (h : publication s read digest p w = true) :
    sourceGate s read p w = true ∧ Delivered p digest (sourceGate s read p w) := by
  obtain ⟨_,_,yes,selected,sound,ok,_⟩ := LLVM.Fallback.published h
  exact ⟨(Bool.and_eq_true_iff.mp yes).1,(Bool.and_eq_true_iff.mp h).2,selected,sound,
    (of_decide_eq_true ok).1,ok⟩

-- A failed source walk already rules out delivery. In particular a
-- link beyond the walk budget needs no further translation checks.
def checkShared (s : SourceStage) (read : Reader) (digest : Digest)
    (p q : Pin) (w : Witness) (hint : Option Index) :=
  matchesPin p q hint &&
    let gate := sourceGate s read p w
    gate && p.interface && LLVM.Fallback.publish (consumer p digest gate) p.key p.offer p.sent (p.stage digest)

@[csimp] theorem check_shared : @check = checkShared := by
  funext s read digest p q w hint
  cases h : sourceGate s read p w with
  | false =>
    have no : publication s read digest p w = false := Bool.eq_false_iff.mpr fun ok =>
      Bool.false_ne_true (h.symm.trans (delivered ok).1)
    simp only [check,checkShared,h,no,Bool.false_and,Bool.and_false]
  | true =>
    simp only [check,checkShared,publication,h,Bool.true_and,Bool.and_assoc]

structure Refinement (p : Pin) (m d : BIR.Generic.V31.Module) (a : Model) : Prop where
  paths : Ground.Refines a.source (calls m.entry p.widths d.image.code)
  target : ∃ sub, LLVM.Fallback.resolve p.key = some sub ∧ sub.image = d ∧
    sub.bir = p.links.release.candidate ∧ sub.name = p.symbol ∧
    Signature d sub.symbol m.entry p.widths ∧ Native a m.entry p.widths sub p.route p.file

-- Quantification is over actual installed machines and the full source
-- word domain. Invocation.live transports termination through stuttering
-- steps. The structural case retains the wrapper and body invariants.
theorem end_to_end (ok : check s read digest p q w hint = true) :
    q = p ∧ Delivered p digest (sourceGate s read p w) ∧
      ∃ m d a, SourceProof s read p w m d a ∧ Refinement p m d a := by
  obtain ⟨l,pub⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,abi⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨gate,done⟩ := delivered pub
  obtain ⟨m,d,a,proof⟩ := validated gate
  obtain ⟨sub,hit,bound,_,route⟩ := done.validated
  have file : sub.bir = p.links.release.candidate :=
    congrArg (fun l : GroundGate.Leaf => l.release.candidate) (List.cons.inj bound.leaves).1.symm
  have name : sub.name = p.symbol := (List.cons.inj bound.exports).1.symm
  have same := bound.decoded
  rw [file,proof.square.final] at same
  cases same
  rw [Pin.interface,proof.square.original,Option.any_some,hit,Option.any_some] at abi
  obtain ⟨paths,runs⟩ := through_release proof.simulation proof.square
  have sig := of_decide_eq_true (Bool.and_eq_true_iff.mp abi).1
  exact ⟨(binding ok).1,done,m,_,a,proof,paths,sub,hit,rfl,file,name,sig,native abi route runs⟩

-- Export the concrete choice used by standalone replay as well as the
-- generic theorem. This includes the proofs of all three source adapters
-- in the independently checked dependency closure.
def stage : String → Option SourceStage
  | "scalar" => some scalar
  | "control" => some control
  | "numeric" => some numeric
  | _ => none

def replay (kind : String) (read : Reader) (digest : Digest)
    (pin supplied : Pin) (w : Witness) (hint : Option Index) :=
  (stage kind).any fun s => check s read digest pin supplied w hint

theorem replayed (ok : replay kind read digest p q w hint = true) :
    ∃ s, stage kind = some s ∧ q = p ∧ Delivered p digest (sourceGate s read p w) ∧
      ∃ m d a, SourceProof s read p w m d a ∧ Refinement p m d a := by
  obtain ⟨s,selected,pass⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨s,selected,end_to_end pass⟩

end Oath.X64.Replay
