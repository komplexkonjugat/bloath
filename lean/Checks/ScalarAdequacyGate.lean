import Lean.Compiler.ImplementedByAttr
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Path
import OathKernel.Adequacy

/- From lean/: lake env lean --run Checks/ScalarAdequacyGate.lean
   Building the module checks the entire umbrella. Execution reconstructs
   jobs from linked v33 images and replays both native evidence formats. -/
namespace Checks.ScalarAdequacyGate
open OathKernel OathKernel.Adequacy OathKernel.Native OathKernel.GraphCheck
open Oath.BIR.Generic

section
open Lean

run_cmd
  let env := (← getEnv).setExporting false
  let family := `OathKernel.Adequacy
  let excluded := [`Oath.Consistency, `Oath.Conversion, `Oath.Elimination, `Oath.Equal,
    `Oath.Graph, `Oath.Infer, `Oath.Module, `Oath.Preservation, `Oath.Primitives,
    `Oath.Reduction, `Oath.Relocation, `Oath.Rewrite, `Oath.Semantics, `Oath.Syntax,
    `Oath.Typing, `Oath.Universe, `Oath.Values, `Oath.Weak, `OathKernel.Dependent]
  -- Follow imports from the umbrella itself. Another import in this gate
  -- must never make an omitted child look covered.
  let mut reached : Std.HashSet Name := {family}
  for mod in env.header.moduleNames.reverse do
    if excluded.any (·.isPrefixOf mod) then throwError "forbidden transitive import {mod}"
    unless reached.contains mod do continue
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for imp in env.header.moduleData[i.toNat]!.imports do
      reached := reached.insert imp.module
  let mut modules : Std.HashSet Name := {family}
  for path in ← (System.FilePath.mk "OathKernel/Adequacy").walkDir do
    unless path.extension == some "lean" do continue
    let mod ← moduleNameOfFileName path none
    unless reached.contains mod && (env.getModuleIdx? mod).isSome do
      throwError "missing from scalar adequacy umbrella: {mod}"
    modules := modules.insert mod
  for mod in env.header.moduleNames do
    if family.isPrefixOf mod && !modules.contains mod then
      throwError "missing source for {mod}"
  -- Include private declarations, generated helpers and definitions.
  -- Namespace alone misses declarations generated under imported names.
  let mut localNames : Std.HashSet Name := {}
  let mut bridge : Std.HashSet Name := {}
  let mut proofs := 0
  for (n, ci) in env.constants do
    let origin := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
    if origin.any ((`OathKernel.Native).isPrefixOf ·) then bridge := bridge.insert n
    unless origin.any (modules.contains ·) || family.isPrefixOf n do continue
    localNames := localNames.insert n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Compiler.getImplementedBy? env n).isSome ||
        (getExternAttrData? env n).isSome then throwError "disallowed declaration {n}"
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on forbidden assumption {ax}"
    if ci.isTheorem then proofs := proofs + 1
  -- Traverse proof dependencies through the local modules and the native
  -- bridge. Stop at the fixed operational and graph-checking boundaries.
  let dependencies := fun (root : Name) => Id.run do
    let mut seen : Std.HashSet Name := {root}
    let mut pending := #[root]
    for _ in [:localNames.size + bridge.size] do
      let some n := pending.back? | break
      pending := pending.pop
      let some ci := env.find? n | break
      for dep in ci.getUsedConstantsAsSet do
        if seen.contains dep then continue
        seen := seen.insert dep
        if localNames.contains dep || bridge.contains dep then pending := pending.push dep
    return seen
  let common := [``native_okp1_consumer_sound, ``native_okc1_consumer_sound,
    ``JobAdapter.check_job_correspondence, ``Job.consumer_sound, ``Query.admission,
    ``Query.coverage, ``Query.adequacy, ``BIR.Visits.rows_read, ``Scalar.reconstruct_sound]
  for root in [``native_checked_contract, ``native_checked_specification, ``native_checked_source,
      ``native_checked_reference, ``native_checked_bounded] do
    let deps := dependencies root
    for dep in common do
      unless deps.contains dep do throwError "{root} bypasses {dep}"
  for root in [``native_refuse_denied, ``native_refuse_fault, ``native_refuse_promise,
      ``native_refuse_undefined, ``native_refuse_root, ``native_refuse_observation,
      ``native_refuse_request] do
    unless (dependencies root).contains ``Replay.checked do throwError "{root} bypasses replay"
  for (root,dep) in [
      (``ContractResult.preserve, ``Oath.BIR.Generic.Batch.Edit.preserve),
      (``BoundedClaim.Adequate.preserve, ``Oath.BIR.Generic.Batch.edit),
      (``Comparison.Result.preserve, ``Oath.BIR.Validate.proposal),
      (``Comparison.Result.reference_denial, ``Oath.BIR.Generic.Batch.Edit.denial),
      (``Comparison.Result.export_denial, ``Oath.BIR.Validate.covers),
      (``Comparison.Result.release, ``Oath.BIR.Opt.Release.Bound.preserve)] do
    unless (dependencies root).contains dep do throwError "{root} bypasses {dep}"
  logInfo m!"Scalar adequacy: {modules.size} modules, {localNames.size} constants \
    ({proofs} theorems) within \{propext, Quot.sound}; no legacy imports"

end

set_option backward.match.sparseCases false

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"scalar adequacy: {label}")

private def bytes (s : String) := s.toUTF8.data.toList

private def image (chunks : List String) (fuel : Nat) : IO Program := do
  let bs := (String.join chunks).toUTF8
  require "bad v33 fixture" (bs.size % 2 == 0 &&
    bs.data.toList.all fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102))
  let digit := fun (x : UInt8) => if x ≤ 57 then x-48 else x-87
  let wire := (List.range (bs.size/2)).map fun i =>
    (16 : UInt8) * digit bs[2*i]! + digit bs[2*i+1]!
  return ⟨wire,fuel⟩

-- Coobyk/bzapfast at 8101be4. Linked report images from Blood 0.0.30,
-- with the sampled functions exported under namespace example.
private def packet := image [
  "4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b",
  "6e6f776e2d6c696e75782d676e750100f59b96a7ef9783d6a701b6a2fbbf80d6ace2ec01c2eeededdaf0ccd5dd01d6aa",
  "f7bac293b3bc7e0400020002030100000000000000010001fb02b2010900000000000000000000000000000000000002",
  "000000000500020100050000000000000000000000000000000000000000000201000200000000000000010101000201",
  "0002000000000000000101010002010000000105010000000101000000000000000001066c6f63616c30000100020200",
  "066c6f63616c30010201000000010574656d703102010000000901010101030202020205000262300500010400000200",
  "040000010201000000010322010000000000010205020109010000000001050003020000000000010105040116020300",
  "000104020300000102623102000107000602030100000001072301000600000004000202623202000106000502030200",
  "000001062301000500000004000302623300000100040262340101010700010001002507010000030701000000000000",
  "000000ff0000010102000009000000000000000000000000000505000000000000000000000002000002000000000001",
  "000200000000000100000001000100000100070100000100226f6174685f696e7075743a6578616d706c652e7061636b",
  "65745f6368616e6e656c730000"] 80

private def source := bytes r#"namespace example
@oath
pub fn packet_channels(toc: u8) -> u64 {
    if (toc & 0x04) != 0 {
        2
    } else {
        1
    }
}
"#

-- normalize_setting_timestamp with an explicit entry clause
-- 0 <= timestamp && timestamp <= 100_000_000_100.
private def timestamp := image [
  "4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b",
  "6e6f776e2d6c696e75782d676e750100e1ec8bcac4ff8cd18401f98decc7e4aa8fecb201fde2cc91fffa8ecb7db8c7db",
  "a1d8a1bff958030002070100000000000000010001b406b2011400000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000030000000000000d00020104030000000000000000000000000002010402",
  "000000000000000101010002010403000000000000000000000000000201040000020104020000000000000001010100",
  "020104000002050001000000010100000201040400000000000000000000000000000000000201040200000000000000",
  "010201000201040400000000000000000000000000000001020100020104000003010001010000000102000002010400",
  "0000000000000001066c6f63616c30000100010300066c6f63616c30010201000000010574656d703102010000000205",
  "74656d703201010000001401010201010202020200010102010101010102010d00026230030001020000020700000001",
  "020100000001032201000000000001010502011800010000010202030000010262310200010000070100000000010023",
  "0100070000000600020262320300010600030207e4d0dbc3f40200000102040000000105220400000000000104050501",
  "180403000001050405000003026233000001000402623402000100000601010000000100230100060000000600050262",
  "35000001000602623601010108000100010025080100000108070c01904e01000702623704000100000900000000010a",
  "000a020780d0dbc3f402000001020b0000000109220b00000000000108050c01190b0a0000010c090a00000802623902",
  "010211000000010e22110000000000010e230200110000000b0009036231300400010d000d0207e807000001020e0000",
  "00010c220e0000000000010b050f011e0e0d000000010b2302000f0000000b000a03623131000008000b036231320101",
  "01100002000107251002000003100107000c02623800040401000000000000000000ff00000101030000001400000000",
  "00000000000000000000000000000000000000000d030000000000000002000002000000000001000300000000000000",
  "020000000001000200000000000100000001000100000002000004000000000000000000020000020000000000010004",
  "0000000000000000000100000001000100000100100100000001000001002e6f6174685f696e7075743a6578616d706c",
  "652e6e6f726d616c697a655f73657474696e675f74696d657374616d700000"] 800

-- Prove the initial truth, compute each selector and introduce the
-- conjunction. This producer only needs the length, never the answers.
private def derivation (n : Nat) : Bytes :=
  let steps := (List.range n).flatMap fun i =>
    [({op:=38,a:=2,b:=4+3*i} : Row), {op:=65,a:=2,b:=5+3*i,c:=2*i,d:=2*i+1}]
  Job.singleProof ([{op:=33,a:=2,b:=2}] ++ steps ++ [{op:=31,a:=2*n}])

private def checksum (bs : Bytes) := bs ++ (Oath.sha256 ⟨bs.toArray⟩).data.toList

-- Pack directly so we can also submit intentionally wrong derivations.
private def envelopes (s : Subject) (pin proof : Bytes) : IO (Replay × Replay) := do
  let some meter := preflight workCap pin proof | throw (IO.userError "bad graph framing")
  let some packed := Codec.pack .D meter.ticks (pin,proof) | throw (IO.userError "cannot pack D")
  let desc := Cert.descriptor s []
  let stmt := checksum (nativeHeader ++ Cert.le 4 desc.length ++ desc ++ pin)
  let okp := checksum ([79,75,80,49] ++ Cert.le 4 pin.length ++ pin ++ proof)
  let okc := Cert.wire ⟨desc,Cert.digest pin,0,packed⟩
  require "OKP1 round trip" (decide (decodeNativeOKP1 okp meter.ticks = some (pin,proof)))
  require "OKC1 round trip"
    (decide (((Cert.decode_cert okc).bind fun c => Codec.expand .D meter.ticks c.compact) =
      some (pin,proof)))
  return (⟨s,meter.ticks,stmt,.okp1 okp⟩,⟨s,meter.ticks,stmt,.okc1 okc⟩)

private def accept (label : String) (q : Query S) (spec : Specification) (p : Program)
    (changed : Replay → Bool) : IO Unit := do
  let j := q.job
  let proof := derivation q.columns.length
  let (rp,rc) ← envelopes j.expected j.consumerPin proof
  let some e := checkGraph rp.budget j.consumerPin proof | throw (IO.userError s!"{label}: graph")
  require "closed graph" (e.last.frame.publicRows == j.root && e.residual.isEmpty &&
    e.state.batch.ticks == rp.budget && !q.columns.isEmpty)
  let digest := Cert.digest (Cert.descriptor (spec.subject p) [])
  for (kind,r) in [("OKP1",rp),("OKC1",rc)] do
    require s!"{label} {kind}" (spec.check p digest r)
    require "short budget" (!({r with budget := r.budget - 1} : Replay).check j)
    let wrong := {r.actual with domain := 0 :: r.actual.domain}
    require "wrong subject" (!({r with actual := wrong} : Replay).check j)
    require "changed request" (!(changed r))
  require "wrong descriptor digest" (!spec.check p (0 :: digest) rp)
  IO.println s!"{label}: OKP1 and OKC1, {q.points.length} inputs, {rp.budget} ticks, residual = []"

-- Keep the header, subject, typed signature, admission and pin consistent
-- with the changed specification. The graph must fail on the actual rows.
private def reject (label : String) (q : Query S) (check : Replay → Bool) : IO Unit := do
  let j := q.job
  let proof := derivation q.columns.length
  let (rp,rc) ← envelopes j.expected j.consumerPin proof
  require s!"{label}: unchanged comparison" (q.columns.any fun p => p.1 != p.2)
  let some s := decodeNativeOKS1 rp.statement | throw (IO.userError "bad negative statement")
  require "negative consumer reconstruction" (Replay.matchesJob j s)
  require s!"{label}: graph accepted" (checkGraph rp.budget j.consumerPin proof).isNone
  require s!"{label}: accepted" (!check rp && !check rc)

private def controls (q : Query S) : IO Unit := do
  let j := q.job
  let proof := derivation q.columns.length
  -- The changed identity is legal. Check both proofs against their
  -- matching alternate job before asking the original job to refuse.
  let root := j.root.modify (j.root.length-1) fun row => {row with c := 0}
  let other := {j with root,consumerPin := Job.singlePin root}
  let (rp,rc) ← envelopes j.expected other.consumerPin proof
  for r in [rp,rc] do
    require "alternate root" (r.check other && !r.check j)
  let some graph := layout j.consumerPin | throw (IO.userError "consumer graph")
  let closed : NativeStatement := ⟨j.expected,graph.parts⟩
  -- Grant the same observation externally. Ordinary graph replay must
  -- report the outstanding site; the closed native reader must refuse.
  let some endRow := j.root.getLast? | throw (IO.userError "empty root")
  let nodes := j.root.dropLast
  let rows := nodes ++ [{op:=16,a:=endRow.b,b:=1},endRow]
  let pin := [71,3,1,0,0,0,1,0] ++ JobAdapter.counts rows.length nodes.length 1 ++
    statement rows ++ List.replicate (mapBytes nodes.length + 2) 0
  let payload := Job.singleProof [{op:=32,a:=2,b:=endRow.b},{op:=31}]
  let (rp,rc) ← envelopes j.expected pin payload
  let some e := checkGraph rp.budget pin payload | throw (IO.userError "empty grant control")
  require "outstanding site" (e.residual.length == 1 && (decodeNativeOKS1 rp.statement).isNone)
  let (.inl okp,.inr okc) := (rp.proof,rc.proof) | throw (IO.userError "proof tags")
  require "OKP1 external grant" (replayNativeOKP1 closed j.expected rp.budget okp).isNone
  require "OKC1 external grant" (replayNativeOKC1 closed j.expected rc.budget okc).isNone

private def contracts : IO Unit := do
  let p ← packet
  let name := octets (bytes "oath_input:example.packet_channels")
  let some a := p.recover name | throw (IO.userError "packet_channels reconstruction")
  let post : Scalar.Pred := .choose (.eq (.zip false 8 (.input 1) (.lit 4)) (.lit 0))
    (.eq (.input 0) (.lit 1)) (.eq (.input 0) (.lit 2))
  let c : Scalar.Contract :=
    {name,params:=[.u8],result:=.u64,pre:={value:=.lit true},
     post:=.predicate {value:=post},witness:=[4]}
  let xs := Contracts.tuples c.params
  let q := Contracts.query c a p none xs
  require "u8 domain" (xs.length == 256 && Contracts.ready c a)
  accept "packet_channels contract" q (.contract c none) p
    (checkContract {c with witness:=[0]} p none)
  controls q
  accept "packet_channels source" (Contracts.query c a p (some source) xs)
    (.contract c (some source)) p (checkContract c p (some (source ++ [0])))
  -- Both mutations leave witness 4 live. The first breaks a promise on
  -- the other branch. The second leaves the precondition undefined at 0.
  let bad := {c with post := .predicate {value := .eq (.input 0) (.lit 2)}}
  let undef := {c with pre := {c.pre with defined := .lt (.lit 0) (.input 0)}}
  for d in [bad,undef] do
    require "negative admission" (Contracts.ready d a)
    reject "packet_channels" (Contracts.query d a p none xs) (checkContract d p none)
  -- The second compilation tests == 0 and swaps the two returns. These
  -- are the only three differing octets in its linked report image.
  let impl := {p with wire := ((p.wire.set 332 21).set 355 2).set 382 1}
  let some b := impl.recover name | throw (IO.userError "packet_channels second compilation")
  let request : Oath.BIR.Reference.Request := ⟨name,name,.u8,.u64,⟨0,255⟩,4⟩
  let pair := Comparison.query request a b p impl (Comparison.points request)
  accept "packet_channels reference" pair (.reference request p) impl
    (Comparison.check {request with interval:=⟨1,255⟩} p impl)

private def bounded : IO Unit := do
  let p ← timestamp
  let name := bytes "oath_input:example.normalize_setting_timestamp"
  let some a := p.recover (octets name) | throw (IO.userError "timestamp reconstruction")
  let cut := 100000000000
  let c : BoundedClaim := ⟨name,.i64,.i64,[cut,cut+1],fun n => if cut < n then n/1000 else n,cut⟩
  for x in c.domain do
    require "timestamp execution" (Counter.observe a.image a.signature (Scalar.Bounded.inputs x)
      .frozen 100 == some (.normal (c.value x)))
  accept "normalize_setting_timestamp bounded" (c.query p a) (.mathematical c) p
    ({c with witness := cut+1}.check p)
  let wrong := {c with value := id}
  reject "timestamp observation" (wrong.query p a) (wrong.check p)
  let outside := {c with domain := [cut,cut+101]}
  require "timestamp denial" (Scalar.observe .contract (Scalar.Bounded.inputs (cut+101)) a.path).excluded
  reject "timestamp denied" (outside.query p a) (outside.check p)

def run : IO Unit := do
  contracts
  bounded
  IO.println "Refused short budgets, wrong subjects, changed requests and roots, external grants, \
    failed promises, undefined conditions, wrong readouts and denied inputs"

end Checks.ScalarAdequacyGate

def main : IO Unit := Checks.ScalarAdequacyGate.run

-- Apply the same restrictions to the executable fixtures and producers.
open Lean in
run_cmd
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (n, ci) in env.constants.map₂ do
    count := count + 1
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Compiler.getImplementedBy? env n).isSome ||
        (getExternAttrData? env n).isSome then throwError "disallowed gate declaration {n}"
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on forbidden assumption {ax}"
  logInfo m!"Scalar gate: audited {count} local declarations"
