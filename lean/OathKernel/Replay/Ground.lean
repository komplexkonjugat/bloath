import OathKernel.Replay.Pin
import OathKernel.Adequacy
import OathKernel.LoopsAdequacy
import OathKernel.BIR.Authorization
import Oath.Wasm.LLVM.Fallback.Build
import Oath.Wasm.Replay.Batch
import Oath.Wasm.Replay.Structural
import Oath.X64.LLVM.Fallback.Build
import Oath.X64.Replay.Optimized
import Oath.X64.Replay.Structural

/- Native ground v1 selects a linked library export and permits no edits.
   The proof checks the public comparison columns. Publication separately
   requires the selected backend's translation and installation checks. -/
namespace OathKernel.Replay.Ground
open Native GraphCheck
open Oath.BIR.Generic
open Oath.Ground
open OathKernel.BIR.Visits (Tests compareWord rows rows_read)
open Adequacy (octets)
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000

structure Pin where
  web : Bool
  bir33 : Bool
  symbol : String
  entry : Bytes
  bir : Bytes
  digest : Bytes
  statements : Bytes
  widths : List Nat
  route : GroundGate.Route
  baseline : Bytes := []
  deriving DecidableEq

def Pin.source (p : Pin) : LoopsAdequacy.Image := ⟨p.entry,p.bir⟩

def installation (web : Bool) := bytes (if web then
  "wasm32; fresh private memory; LLVM native words, no writable reservation or trap channel; structural i64 words, trap record [0,16), discard poisoned instance; allocator Heap.Contract, exhaustion observable"
  else
  "Linux x86-64 ELF64 ET_DYN; SysV; MXCSR=1f80; executable text; disjoint stack and TLS; blood_last_trap_code; LLVM=_setjmp; structural=blood_entry; contracted services")

def Pin.subject (p : Pin) : Subject :=
  let target : JobTarget := if p.bir33 then .bir33 [33,1]
    else if p.web then .wasm p.digest else .x64 p.digest
  ⟨target,p.entry,[bytes p.symbol,p.digest],p.bir,[],p.bir,p.bir,
    installation p.web,bytes "e2ev-v1: return or contract trap",[]⟩

def commitment (p : Pin) (digest : Bytes) :=
  sha (bytes "e2ev-v1" ++ [if p.web then 2 else 3,if p.bir33 then 1 else 0] ++
    Cert.blob (bytes p.symbol) ++ sha p.bir ++ digest)

def columns (p : Pin) (file : Bytes) : Tests :=
  let wanted := commitment p p.digest
  let actual := commitment p (sha file)
  (List.range 4).flatMap fun i =>
    compareWord 64 (some (Cert.uint wanted (8*i) 8)) (some (Cert.uint actual (8*i) 8))

-- A pinned library may precede the final frame. Retain its complete
-- pin, but reconstruct the final sequent independently from both images.
def comparisonJob (subject : Subject) (pin : Bytes) (xs : Tests) : Job Unit where
  expected := subject
  root := rows xs
  consumerPin := pin
  η := fun _ _ => False
  permitted := fun _ => False
  required := fun _ => True
  represents := fun _ ρ => ρ = plain fun _ => .nil
  correct := fun s _ => s = subject ∧ Adequacy.Agree xs

def Pin.job (p : Pin) (file : Bytes) :=
  comparisonJob p.subject (pinBytes p.statements) (columns p file)

private theorem agreement {s : Subject} {pin : Bytes} {xs : Tests}
    (goals : let j := comparisonJob s pin xs
             j.Admission → j.Coverage → j.Adequacy → ∀ x, j.goal x) : Adequacy.Agree xs := by
  let j := comparisonJob s pin xs
  have prem := (rows_read xs (plain fun _ => .nil) j.η).1
  have live : j.Admission := ⟨(),_,trivial,rfl,prem⟩
  have cover : j.Coverage := fun _ _ => ⟨_,rfl,prem⟩
  have adequate : j.Adequacy := fun _ ρ _ _ _ h => ⟨rfl,(rows_read xs ρ j.η).2 h⟩
  exact (goals live cover adequate () trivial).2

def Pin.pair (p : Pin) : GroundGate.Pair := ⟨p.source.bytes,p.source.bytes,[]⟩

def Pin.key (p : Pin) : GroundGate.Key :=
  let platform := if p.web then GroundGate.wasm else GroundGate.linux
  let profile := "Blood 0.0.30 c28f09053cb2fdabfd3bd6ee6aa8222ad3614309; BIR v33; "
  let compiler := bytes (profile ++ platform.triple ++ "; cdylib; release -O3; no LTO")
  ⟨platform,octets (installation p.web),octets compiler,[("optimized.bir",p.source.bytes)],
    [p.symbol],[⟨p.source.name,octets p.statements,p.symbol,p.pair,p.pair⟩]⟩

def Pin.sent (p : Pin) := if p.route = .structural then [p.key] else []

def widths (m : V31.Module) (symbol : String) : Option (List Nat) := do
  let e ← Oath.BIR.Opt.Release.exportAt m (m.entry,octets (bytes symbol))
  e.params.mapM fun (_,t) => match t with | .word w => some w | .view _ => none

def selected (p : Pin) (m : V31.Module) :=
  decide (m.names.filter (·.1 == m.entry) = [(m.entry,p.source.name)] ∧
    widths m p.symbol = some p.widths) && Oath.BIR.Generic.Batch.validate [] p.source.bytes p.source.bytes

def authorize (p q : Pin) (a : Adequacy.Replay) (file : Bytes) : Bool :=
  decide (q = p ∧ a.statement = p.statements ∧ p.digest.length = 32 ∧
    p.bir.length ≤ 4194304 ∧ file.length ≤ (if p.web then 4194304 else 16777216) ∧
    sha file = p.digest) &&
    (V31.decodeModule p.source.bytes).any (selected p) && a.check (p.job file)

variable {p q : Pin} {a : Adequacy.Replay} {file : Bytes}

structure Authority (p q : Pin) (a : Adequacy.Replay) (file : Bytes) : Prop where
  same : q = p
  statement : a.statement = p.statements
  digest : sha file = p.digest
  actual : a.actual = p.subject
  closed : ∃ s, a.Bound (p.job file) s
  columnsAgree : Adequacy.Agree (columns p file)
  linked : ∃ m, V31.decodeModule p.source.bytes = some m ∧ selected p m
  preserved : ∀ dom, GroundGate.Preserved p.pair dom

theorem authorized (ok : authorize p q a file) : Authority p q a file := by
  obtain ⟨tests,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sel,linked⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨same,stmt,_,_,_,digest⟩ := of_decide_eq_true sel
  obtain ⟨m,read,valid⟩ := (Option.any_eq_true ..).mp linked
  obtain ⟨s,bound,goals⟩ := Adequacy.Replay.checked checked
  refine ⟨same,stmt,digest,bound.subject,⟨s,bound⟩,agreement (s := p.subject) (pin := pinBytes p.statements) goals,
    ⟨m,read,valid⟩,?_⟩
  intro dom
  apply GroundBridge.preserved read (Bool.and_eq_true_iff.mp valid).2
  rintro _ _ ⟨ctl,_⟩ _
  cases ctl with
  | stop => trivial
  | run => exact fun _ mem => False.elim (List.not_mem_nil mem)

-- Recover fixed streams at the original budget before testing a smaller
-- one. Refusal applies even when compact expansion itself runs out.
def Opened (proof : Adequacy.Proof) (budget : Nat) (x : Codec.Streams) : Prop :=
  match proof with
  | .inl raw => decodeNativeOKP1 raw budget = some x
  | .inr raw => ∃ c, Cert.decode_cert raw = some c ∧ Codec.expand .D budget c.compact = some x

variable {budget : Nat} {x : Codec.Streams} {e : Evidence}

private theorem refused (deny : ∀ s, match a.proof with
    | .inl raw => replayNativeOKP1 s a.actual a.budget raw = none
    | .inr raw => replayNativeOKC1 s a.actual a.budget raw = none) :
    authorize p q a file = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,_,pass⟩ := (Option.any_eq_true ..).mp checked
  have replay := (Bool.and_eq_true_iff.mp pass).2
  specialize deny s
  cases eq : a.proof <;> rw [eq] at deny replay <;> dsimp only at deny replay <;>
    rw [deny] at replay <;> contradiction

theorem short (read : Opened a.proof budget x) (checked : checkGraph budget x.1 x.2 = some e) :
    authorize p q {a with budget := e.state.batch.ticks-1} file = false := by
  apply refused
  intro s
  dsimp only
  cases eq : a.proof <;> rw [eq,Opened] at read
  · exact native_okp1_short_budget_refused read checked
  obtain ⟨_,dec,expand⟩ := read
  exact native_okc1_short_budget_refused dec expand checked

theorem residual (read : Opened a.proof a.budget x)
    (checked : checkGraph a.budget x.1 x.2 = some e) (bad : e.residual ≠ []) :
    authorize p q a file = false := by
  apply refused
  intro s
  cases eq : a.proof <;> rw [eq,Opened] at read
  · exact native_okp1_residual_refused read checked bad
  obtain ⟨_,dec,expand⟩ := read
  exact native_okc1_residual_refused dec expand checked bad

namespace Wasm
open Oath.Wasm
open Oath.Wasm.Replay

def base (p : Pin) : LLVM.Fallback.Lookup := fun k =>
  if k = p.key then some {bytes := octets p.baseline} else none

def install (k : GroundGate.Key) (r : GroundGate.Route) (bs : Oath.Wasm.Bytes) :=
  decide (k.installation = octets (installation true)) && (Oath.Wasm.validate bs).any fun m =>
    decide (m.start = none ∧ (m.imports = [] ∨
      (r = .structural ∧ m.imports = Structural.Heap.imports ∧
        m.types.head? = some (Structural.signatureOf 3)))) &&
    k.exports.all (fun sym => ((m.exported (octets (bytes sym))).bind m.definition).isSome) &&
    match m.memories with
    | [mem] => decide (0 < mem.lower ∧ (r = .structural → mem.upper = some mem.lower)) &&
      m.exports.any (fun e => decide (e.kind = .memory ∧ e.index = 0))
    | _ => false

def consumer (p : Pin) (gate : Bool) : LLVM.Fallback.Consumer :=
  ⟨fun k => gate && decide (k = p.key),base p,fun bs => octets (sha (bs.map Nat.toUInt8)),install⟩

def offer (p : Pin) (file : OathKernel.Bytes) : LLVM.Fallback.Offer := fun _ =>
  if p.route = .llvm then some (octets file,none) else none

def stage (p : Pin) (file : OathKernel.Bytes) : LLVM.Fallback.Stage :=
  ⟨[LLVM.Fallback.filename],none,⟨p.route,octets file,octets p.digest,octets (installation true)⟩⟩

def profile (p : Pin) :=
  (LLVM.Fallback.resolve p.key).any fun sub =>
    decide (Oath.BIR.Opt.Release.exportAt sub.image (sub.image.entry,sub.symbol) =
      some (entry sub.image.entry sub.symbol p.widths)) &&
    (p.route == .llvm || !Structural.Complete.Fold.signature sub.image sub.symbol)

def replay (p q : Pin) (a : Adequacy.Replay) (file : OathKernel.Bytes) :=
  let gate := authorize p q a file
  p.web && gate && profile p &&
    LLVM.Fallback.publish (consumer p gate) p.key (offer p file) p.sent (stage p file)

theorem binding (h : replay p q a file) : Authority p q a file :=
  authorized (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem substituted (bad : q ≠ p) : replay p q a file = false :=
  Bool.eq_false_iff.mpr fun ok => bad (binding ok).same

theorem wrong_subject (bad : a.actual ≠ p.subject) : replay p q a file = false :=
  Bool.eq_false_iff.mpr fun ok => bad (binding ok).actual

theorem short_budget_refused (read : Opened a.proof budget x) (checked : checkGraph budget x.1 x.2 = some e) :
    replay p q {a with budget := e.state.batch.ticks-1} file = false := by
  simp only [replay,short read checked,Bool.and_false,Bool.false_and]

theorem residual_refused (read : Opened a.proof a.budget x)
    (checked : checkGraph a.budget x.1 x.2 = some e) (bad : e.residual ≠ []) :
    replay p q a file = false := by
  simp only [replay,residual read checked bad,Bool.and_false,Bool.false_and]

def Target (p : Pin) (file : OathKernel.Bytes) (s : LLVM.Fallback.Subject) :=
  ∀ model, Oath.Ground.Refines model (bir p.widths s.image.entry s.image.image.code) →
    match p.route with
    | .llvm => Optimized model s.image s.symbol p.widths (octets file)
    | .structural => Lowered model s.image s.symbol p.widths (octets file)

theorem replayed (ok : replay p q a file) :
    Authority p q a file ∧ p.web = true ∧
    LLVM.Fallback.Refines (base p) p.key p.route (octets file) ∧
    install p.key p.route (octets file) ∧
    ∃ sub, LLVM.Fallback.resolve p.key = some sub ∧ sub.bir = p.source.bytes ∧
      Signature sub.image sub.symbol p.widths ∧ Target p file sub := by
  have auth := binding ok
  obtain ⟨tests,pub⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨tests,abi⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨web,_⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨_,_,recheck,_,_,valid,installed,_⟩ := LLVM.Fallback.published pub
  refine ⟨auth,web,valid,installed,?_⟩
  obtain ⟨sub,found,bound,_⟩ := valid
  rw [profile,found,Option.any_some] at abi
  obtain ⟨sig,words⟩ := Bool.and_eq_true_iff.mp abi
  have signature := of_decide_eq_true sig
  have same : sub.bir = p.source.bytes :=
    congrArg (fun l : GroundGate.Leaf => l.release.candidate) (List.cons.inj bound.leaves).1.symm
  refine ⟨sub,found,same,signature,?_⟩
  intro model runs
  change LLVM.Fallback.recheck (base p) p.key p.route (octets file) = true at recheck
  unfold LLVM.Fallback.recheck at recheck
  cases route : p.route <;> rw [route] at recheck words
  · simp only [LLVM.Fallback.fast,found,Option.any_some,base,ite_true] at recheck
    obtain ⟨_,_,pass⟩ := (Option.any_eq_true ..).mp recheck
    exact Oath.Wasm.Replay.optimized signature bound.decoded runs (Bool.and_eq_true_iff.mp pass).2
  obtain ⟨⟨_,method⟩,_,pass⟩ := (Option.any_eq_true ..).mp recheck
  rw [LLVM.Fallback.structural,found,Option.any_some] at pass
  refine lowered signature bound.decoded runs (method := method) ?_ pass
  rintro rfl
  have yes := (Structural.Complete.Fold.correspondence pass).1
  rw [yes] at words
  contradiction

end Wasm

namespace X64
open Oath.X64
open Oath.X64.Replay

def install (k : GroundGate.Key) (_ : GroundGate.Route) (elf : Oath.X64.Bytes) :=
  decide (k.installation = octets (installation false) ∧ elf.extract 0 7 = #[127,69,76,70,2,1,1] ∧
    elf.u16 16 = some 3 ∧ elf.u16 18 = some 62)

def consumer (p : Pin) (gate : Bool) : LLVM.Fallback.Consumer :=
  ⟨fun k => gate && decide (k = p.key),fun elf => octets (sha elf.toList),install⟩

def offer (p : Pin) (file : OathKernel.Bytes) : LLVM.Fallback.Offer := fun _ =>
  if p.route = .llvm then some (file.toArray,none) else none

def stage (p : Pin) (file : OathKernel.Bytes) : LLVM.Fallback.Stage :=
  ⟨[LLVM.Fallback.filename],none,⟨p.route,file.toArray,octets p.digest,octets (installation false)⟩⟩

def profile (p : Pin) :=
  (LLVM.Fallback.resolve p.key).any fun sub =>
    decide (Oath.BIR.Opt.Release.exportAt sub.image (sub.image.entry,sub.symbol.map UInt8.toNat) =
      some ⟨sub.image.entry,sub.symbol.map UInt8.toNat,params p.widths 0⟩) &&
    match p.route with
    | .llvm => true
    | .structural => (Structural.DSO.plan sub.image).any fun plan =>
      decide (plan.program.code = sub.image.image.code ∧ plan.entry.id = sub.image.entry ∧
        plan.entry.params = params p.widths 0)

def replay (p q : Pin) (a : Adequacy.Replay) (file : OathKernel.Bytes) :=
  let gate := authorize p q a file
  !p.web && gate && profile p &&
    LLVM.Fallback.publish (consumer p gate) p.key (offer p file) p.sent (stage p file)

theorem binding (h : replay p q a file) : Authority p q a file :=
  authorized (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem substituted (bad : q ≠ p) : replay p q a file = false :=
  Bool.eq_false_iff.mpr fun ok => bad (binding ok).same

theorem wrong_subject (bad : a.actual ≠ p.subject) : replay p q a file = false :=
  Bool.eq_false_iff.mpr fun ok => bad (binding ok).actual

theorem short_budget_refused (read : Opened a.proof budget x) (checked : checkGraph budget x.1 x.2 = some e) :
    replay p q {a with budget := e.state.batch.ticks-1} file = false := by
  simp only [replay,short read checked,Bool.and_false,Bool.false_and]

theorem residual_refused (read : Opened a.proof a.budget x)
    (checked : checkGraph a.budget x.1 x.2 = some e) (bad : e.residual ≠ []) :
    replay p q a file = false := by
  simp only [replay,residual read checked bad,Bool.and_false,Bool.false_and]

def Target (p : Pin) (file : OathKernel.Bytes) (s : LLVM.Fallback.Subject) :=
  ∀ model, (∀ x, ReleaseRun model x s.image.image.code (start s.image.entry p.widths x)) →
    match p.route with
    | .llvm => Optimized model s file.toArray
    | .structural => ∃ plan t, Structural.DSO.Correspondence s.image file.toArray plan t ∧
      plan.program.code = s.image.image.code ∧ Shared model s.image.entry p.widths plan t

theorem replayed (ok : replay p q a file) :
    Authority p q a file ∧ p.web = false ∧
    LLVM.Fallback.Refines p.key p.route file.toArray ∧ install p.key p.route file.toArray ∧
    ∃ sub, LLVM.Fallback.resolve p.key = some sub ∧ sub.bir = p.source.bytes ∧
      Signature sub.image sub.symbol sub.image.entry p.widths ∧ Target p file sub := by
  have auth := binding ok
  obtain ⟨tests,pub⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨tests,abi⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨web,_⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨_,_,_,_,valid,installed,_⟩ := LLVM.Fallback.published pub
  refine ⟨auth,Bool.not_eq_true' _ |>.mp web,valid,installed,?_⟩
  obtain ⟨sub,found,bound,_,route⟩ := valid
  rw [profile,found,Option.any_some] at abi
  obtain ⟨sig,extra⟩ := Bool.and_eq_true_iff.mp abi
  have signature := of_decide_eq_true sig
  have same : sub.bir = p.source.bytes :=
    congrArg (fun l : GroundGate.Leaf => l.release.candidate) (List.cons.inj bound.leaves).1.symm
  refine ⟨sub,found,same,signature,?_⟩
  intro model runs
  dsimp only [stage] at route
  cases r : p.route <;> rw [r] at route extra
  · exact Oath.X64.Replay.optimized route signature runs
  obtain ⟨_,_,plan,t,corr,_⟩ := route
  rw [corr.source.selected,Option.any_some] at extra
  obtain ⟨sameCode,id,slots⟩ := of_decide_eq_true extra
  exact ⟨plan,t,corr,sameCode,shared corr sameCode (covers id slots) runs⟩

end X64
end OathKernel.Replay.Ground
