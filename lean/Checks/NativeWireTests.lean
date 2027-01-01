import OathKernel.Native
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Run from lean/ with `lake env lean --run Checks/NativeWireTests.lean`.
   Keep the import environment separate from the rest of the test suite. -/
namespace Checks.NativeWire

open Lean in
run_cmd
  let env := (← getEnv).setExporting false
  let legacy := [`Oath.Consistency, `Oath.Conversion, `Oath.Elimination, `Oath.Equal,
    `Oath.Graph, `Oath.Infer, `Oath.Module, `Oath.Preservation, `Oath.Primitives,
    `Oath.Reduction, `Oath.Relocation, `Oath.Rewrite, `Oath.Semantics, `Oath.Syntax,
    `Oath.Typing, `Oath.Universe, `Oath.Values, `Oath.Weak]
  for mod in env.header.moduleNames do
    if legacy.contains mod || (`OathKernel.Dependent).isPrefixOf mod then
      throwError "legacy dependency in native import closure: {mod}"
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (name,decl) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx.toNat]!
    unless (`OathKernel.Native).isPrefixOf origin || (`OathKernel.Native).isPrefixOf name do
      continue
    if decl.isTheorem then count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext,``Quot.sound].contains ax do throwError "{name} uses {ax}"
      unless seen.contains ax do seen := seen.push ax
  unless count > 0 && env.header.moduleNames.contains `OathKernel.Native do
    throwError "missing native theorem closure"
  logInfo m!"Native: {count} theorems, axioms {seen}, no legacy modules (18 surface + 8 dependent)"

open OathKernel OathKernel.Native OathKernel.GraphCheck

-- Use the same sampled recording.thumbnail slice and two-module cut as
-- declarative/payload_tests.blood. The extra test runs in a temporary
-- copy because the Blood planner and sealing path are package-local.
private def producer := r#"namespace oath.declarative

priv fn envelope(x: oath_kernel.Streams) -> Vec<u8> {
    let b = std.bytes.of_str("OKP1")
    b.push_u32_le(x.pin.len().to_u32())
    b.push_bytes(x.pin.view_of())
    b.push_bytes(x.proof.view_of())
    let sum = std.crypto.sha256(b.view_of())
    b.push_bytes(sum)
    move b
}

test "export native wire vectors to Lean" provide { std.sys.SystemFs } {
    let d = Dag.new()
    let h = dimensions(mut d)
    let (modules,proofs) = zero_branch(mut d,h)
    let s = thumbnail()
    let plan = d.plan(s,modules) ?? fail std.Malformed { at: 0 }
    let cap = oath_kernel.WORK_CAP
    let p = plan.seal(d,s,cap,proofs,.OKP1) ?? fail std.Malformed { at: 1 }
    let c = plan.seal(d,s,cap,proofs,.OKC1) ?? fail std.Malformed { at: 2 }
    assert p.statements == c.statements
    let fixed = decode_proof(p.evidence.view_of(),cap) ?? fail std.Malformed { at: 3 }
    let packed = oath_kernel.pack_graph(oath_kernel.CODEC_C,cap,fixed.pin.view_of(),fixed.proof.view_of())
        ?? fail std.Malformed { at: 4 }
    let raw = envelope(fixed)
    let compact = envelope(packed)
    let lo = 0u64
    let hi = cap
    while hi-lo > 1 {
        let mid = (hi+lo)/2
        if plan.statement.replay(s,mid,p,.OKP1) { hi = mid } else { lo = mid }
    }
    assert plan.statement.replay(s,hi,p,.OKP1) && plan.statement.replay(s,hi,c,.OKC1)
    assert !plan.statement.replay(s,lo,p,.OKP1) && !plan.statement.replay(s,lo,c,.OKC1)
    assert replay_pinned(p.statements.view_of(),s,hi,raw.view_of(),.OKP1)
    assert replay_pinned(p.statements.view_of(),s,hi,compact.view_of(),.OKP1)
    let ticks: Vec<u8> = []
    ticks.push_u64_le(hi)
    std.sys.Fs.write_atomic("ticks",ticks.view_of())?
    std.sys.Fs.write_atomic("thumbnail.oks",p.statements.view_of())?
    std.sys.Fs.write_atomic("thumbnail.okp",p.evidence.view_of())?
    std.sys.Fs.write_atomic("thumbnail.okc",c.evidence.view_of())?
    std.sys.Fs.write_atomic("fixed.okp",raw.view_of())?
    std.sys.Fs.write_atomic("compact.okp",compact.view_of())?
    for i in 1..4 {
        let variant = plan.statement.clone()
        variant.expected.target = match i {
            1 => .Bir33([33,0])
            2 => .Wasm([0,2])
            _ => .X64([3,0])
        }
        variant.expected.edits.push(oath_kernel.EditSite { function: 1, block: 256, instruction: 4294967297 })
        variant.expected.external_policy = [4,5]
        let bytes = variant.encode() ?? fail std.Malformed { at: 5 }
        std.sys.Fs.write_atomic("profile-$i.oks",bytes.view_of())?
    }
}
"#

private def generate (tmp : System.FilePath) : IO System.FilePath := do
  let dir := tmp / "checkout"
  IO.FS.createDir dir
  let _ ← IO.Process.run {cmd := "cp", args := #["-R","../kernel","../declarative",dir.toString]}
  IO.FS.writeFile (dir / "workspace.blood") "Workspace { members: [\"kernel\", \"declarative\"] }\n"
  IO.FS.writeFile (dir / "declarative/lean_wire_tests.blood") producer
  let result ← IO.Process.output {
    cmd := "blood", cwd := some dir
    args := #["test","declarative","--engine","native","-k","export native wire vectors to Lean"]
    env := #[("BLOOD_DB",some (tmp / "db").toString),("TMPDIR",some tmp.toString),
             ("BLOOD_OFFLINE",some "1"),("BLOOD_NO_VERDICT_CACHE",some "1")]}
  unless result.exitCode == 0 do
    throw (IO.userError s!"Blood vector generation failed: {result.stdout}\n{result.stderr}")
  return dir

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def thumbnail : Subject :=
  let header := List.replicate 20 0 ++ [2] ++ List.replicate 19 0
  let after := bytes "fst(dimensions)==0 => None"
  ⟨.sourceFragment,bytes "recording.thumbnail",[header],
    bytes "width=le32(16);height=le32(20);width==0 => None",[],after,after,
    bytes "40 byte header",bytes "zero width",[]⟩

-- Reconstruct the consumer without reading any OKS1, OKP1 or OKC1 bytes.
-- The second frame imports the first frame's equality using its pair ID.
private def consumer (identity : Nat) : NativeStatement :=
  let common : List Row := [{op:=7},{op:=0},{op:=2,a:=1,b:=1},{op:=2,a:=1,b:=2},
    {op:=2,a:=1,b:=3},{op:=3,a:=4}]
  let width : Row := {op:=9,a:=5,b:=1}
  let first : Frame := ⟨common ++ [width,{op:=17,b:=6,c:=4}],#[0,1,2,3,4,5,6],#[]⟩
  let second : Frame := ⟨common ++ [{op:=5,a:=5,b:=1,c:=4},{op:=9,a:=6,b:=1},
    width,{op:=16,a:=8,b:=4},{op:=17,b:=7,c:=identity}],#[0,1,2,3,4,5,7,8,6],#[1]⟩
  ⟨thumbnail,[⟨[],[first]⟩,⟨[0],[second]⟩]⟩

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"native wire: {label}")

private def flip (raw : Bytes) (i : Nat) : Bytes := raw.modify i (· ^^^ 1)

private def reseal (raw : Bytes) : Bytes :=
  let data := raw.take (raw.length - 32)
  data ++ (Oath.sha256 ⟨data.toArray⟩).data.toList

private def read (dir : System.FilePath) (name : String) : IO Bytes := do
  return (← IO.FS.readBinFile (dir / name)).data.toList

private def checkStatement (dir : System.FilePath) (job : JobAdapter.ByteJob) : IO Unit := do
  let raw ← read dir "thumbnail.oks"
  let some s := decodeNativeOKS1 raw | throw (IO.userError "Blood OKS1 refused")
  let some b := s.job | throw (IO.userError "decoded statement refused")
  require "subject, consumer pin and root"
    (decide (s.expected = thumbnail ∧ b.consumerPin = job.consumerPin ∧ b.root = job.root ∧
      job.consumerPin = pinBytes raw ∧ Cert.descriptor thumbnail [] = descriptorBytes raw))
  for (i,target) in [(1,JobTarget.bir33 [33,0]),(2,.wasm [0,2]),(3,.x64 [3,0])] do
    let some variant := decodeNativeOKS1 (← read dir s!"profile-{i}.oks")
      | throw (IO.userError s!"Blood OKS1 profile {i} refused")
    let expected := {thumbnail with target, edits := [⟨1,256,4294967297⟩], externalPolicy := [4,5]}
    require s!"profile {i} and u64 edit" (decide (variant.expected = expected))
  let pin := 10 + (descriptorBytes raw).length
  require "OKS1 checksum" (decodeNativeOKS1 (flip raw 20)).isNone
  require "permission book" (decodeNativeOKS1 (reseal (flip raw (pin-8)))).isNone
  require "external grant" (decodeNativeOKS1 (reseal (flip raw (raw.length-34)))).isNone
  require "OMS1" (decodeNativeOKS1 [79,77,83,1]).isNone
  require "surface OKS1" (decodeNativeOKS1 (reseal (raw.set 4 2))).isNone

private def checkEvidence (dir : System.FilePath) (job : JobAdapter.ByteJob) : IO Unit := do
  let s := consumer 1
  let wrong := {thumbnail with linked := thumbnail.linked.map (flip · 16)}
  let other := consumer 4
  let some alternate := other.job | throw (IO.userError "invalid alternate consumer")
  require "independent alternate pin" (alternate.consumerPin != job.consumerPin)
  let ticks := Cert.uint (← read dir "ticks") 0 8
  let some fixed := decodeNativeOKP1 (← read dir "fixed.okp") ticks
    | throw (IO.userError "fixed OKP1 refused")
  require "fixed G 03 pin" (fixed.1 == job.consumerPin)
  for (file,tag) in [("fixed.okp",(71 : UInt8)),("compact.okp",28),("thumbnail.okp",29)] do
    let raw ← read dir file
    require s!"{file} transport" (raw[8]? == some tag && decodeNativeOKP1 raw ticks == some fixed)
    let some result := replayNativeOKP1 s thumbnail ticks raw
      | throw (IO.userError s!"{file} refused")
    require s!"{file} binding" (result.inputs == fixed && result.residual.isEmpty &&
      result.state.batch.ticks == ticks && body result.last.frame.publicRows == job.root)
    require s!"{file} short" (replayNativeOKP1 s thumbnail (ticks-1) raw).isNone
    require s!"{file} wrong subject" (replayNativeOKP1 s wrong ticks raw).isNone
    require s!"{file} wrong pin" (replayNativeOKP1 other thumbnail ticks raw).isNone
    let damaged := flip raw (raw.length-33)
    require s!"{file} checksum" (decodeNativeOKP1 damaged ticks).isNone
    require s!"{file} damaged proof" (replayNativeOKP1 s thumbnail ticks (reseal damaged)).isNone
  let cert ← read dir "thumbnail.okc"
  let some report := replayNativeOKC1 s thumbnail ticks cert | throw (IO.userError "OKC1 refused")
  require "OKC1 closed" (report.mask == 0 && report.residual.isEmpty)
  require "OKC1 short" (replayNativeOKC1 s thumbnail (ticks-1) cert).isNone
  require "OKC1 wrong subject" (replayNativeOKC1 s wrong ticks cert).isNone
  require "OKC1 wrong pin" (replayNativeOKC1 other thumbnail ticks cert).isNone
  require "OKC1 checksum" (replayNativeOKC1 s thumbnail ticks (flip cert (cert.length-1))).isNone
  require "OKC1 mask" (replayNativeOKC1 s thumbnail ticks (reseal (flip cert 13))).isNone
  IO.println s!"recording.thumbnail: OKS1 (4 targets), OKP1 (G 03/C/D), OKC1; Blood and Lean ticks={ticks}, negative controls passed"

def run : IO Unit := IO.FS.withTempDir fun tmp => do
  let dir ← generate (← IO.FS.realPath tmp)
  let some job := (consumer 1).job | throw (IO.userError "consumer reconstruction refused")
  checkStatement dir job
  checkEvidence dir job

end Checks.NativeWire

def main : IO Unit := Checks.NativeWire.run
