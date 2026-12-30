import Checks.AcceptanceForms
import Checks.X64ReplayExec
import Checks.WasmFallbackTests

/- The ledger fixtures authorize captured translations. Only the separate
   native consumer checks below claim source refinement and safety. -/
namespace Checks.Acceptance
open Oath.Ground
open GroundGate (Key Route)
set_option backward.match.sparseCases false

-- A validated loop, two genuine declines, then EOF. Preserve the empty
-- first and last batches. Audit and completeness can fail independently.
private def reconcile {File Hint Proof : Type} [DecidableEq File] (label : String)
    (p : Ledger.Policy File Hint Proof) (keys : List Key) (sent : List (Option Key))
    (log : List (Ledger.Row File)) : IO Unit := do
  let [loop,a,b] := keys | throw (IO.userError label)
  let [none,some x,some y] := sent | throw (IO.userError s!"{label}: expected two declines")
  let [fast,left,right] := log | throw (IO.userError s!"{label}: incomplete log")
  let f : Ledger.Batches := [[loop],[a,b],[]]
  let s : Ledger.Batches := [[],[x,y],[]]
  let audit := fun batches rows => decide (Ledger.Audit p f batches rows)
  require s!"{label}: routes" (decide (x = a ∧ y = b ∧
    log.map (fun r => r.output.map Ledger.Seal.route) = [some .llvm,some .structural,some .structural]))
  require s!"{label}: audited through EOF" (audit s log && decide (Ledger.Complete log) &&
    Ledger.deliver p f s log)
  for bad in [[[],[a,a],[]],[[],[b,a],[]],[[],[a],[]],[[],[a,b]],[[],[a,b],[],[]],[[a],[b],[]]] do
    require s!"{label}: decline stream" (!audit bad log)
  for bad in [[fast,left,left],[fast,right,left],log.dropLast,log ++ [right]] do
    require s!"{label}: inaccurate complete log" (decide (Ledger.Complete bad) && !audit s bad)
  let fail := {p with install := fun k r file => decide (k ≠ b) && p.install k r file}
  let incomplete := [fast,left,{right with output := none}]
  require s!"{label}: accurate failed installation" (decide (Ledger.Audit fail f s incomplete) &&
    !decide (Ledger.Complete incomplete) && !Ledger.deliver fail f s incomplete)

section Native
open Oath.X64 Oath.X64.Replay
open X64FallbackExec (Sample freeze compile saved digest)

private def composedReplay (k : Key) (name : String) (elf : Bytes)
    (declined : Option Bytes) : IO Unit := do
  let src : Oath.Source.Selection := ⟨.linux64,⟨[],[octets "example",octets name]⟩,[],
    k.sources.filter (·.1 != "package.blood")⟩
  let some sub := LLVM.Fallback.resolve k | throw (IO.userError name)
  let text ← IO.FS.readFile s!"Checks/x64replay/{name}-plan.hex"
  let raw := (← unhex text.trimAscii.toString).data.toList.map UInt8.toNat
  -- Restore the checked shift and its checked plan bit on the input side.
  let edit := name == "bits"
  let wire := if edit then sub.bir.set 267 13 else sub.bir
  let plan := if edit then raw.set 31 0 else raw
  let some m := Oath.BIR.Generic.V31.decodeModule wire | throw (IO.userError "link")
  let some f := Oath.BIR.Generic.Safety.recover m | throw (IO.userError "safety frame")
  let some rs := (f.inventory false).mapM (Oath.BIR.Generic.Safety.request f)
    | throw (IO.userError "checked requests")
  let pair : GroundGate.Pair := ⟨wire,sub.bir,rs⟩
  let route : Route := if declined.isSome then .structural else .llvm
  let p : Pin := ⟨src,(k.sources.lookup "package.blood").getD [],name,[32,32],compiler,none,
    ⟨pair,pair⟩,contract,route,elf,declined⟩
  let reader : Reader := ⟨fun _ _ => none,fun _ _ => ""⟩
  let replay := fun a b v h => check composed reader digest a b v h
  let w := Witness.safety ⟨plan,none⟩
  let some idx := p.index | throw (IO.userError "missing instruction boundaries")
  require s!"{name}: composed release" (rs.length == edit.toNat && Oath.Source.Compose.release src pair &&
    !composed.check src wire [32,64] && !Oath.Source.Compose.stage src wire [1])
  require s!"{name}: fresh and cached consumer" (replay p p w none && replay p p w (some idx) &&
    !replay p p w (some idx.dropLast) && !replay p p (.safety ⟨plan.set 0 0,none⟩) (some idx) &&
    !replay p {p with installation := []} w (some idx))
  if name == "lesser" then
    let other := (← IO.FS.readFile "Checks/x64llvm/scalar.blood").replace "x < y" "x <= y"
    let files := src.sources.map fun (n,b) => (n,if n == "scalar.blood" then octets other else b)
    let q := {p with source := {src with sources := files}}
    require "same ELF and index, changed source predicate" (decide (p.source ≠ q.source) &&
      !Oath.Source.Compose.stage q.source wire [] && !replay p q w (some idx) &&
      !replay q q w none && !replay q q w (some idx))

private def native (live : Bool) : IO Unit := IO.FS.withTempDir fun dir => do
  let app ← if live then some <$> X64FallbackExec.probe dir else pure none
  let samples := X64FallbackExec.samples.filter fun s => ["rotate","scale_probe","neutral"].contains s.name
  let keys ← samples.mapM freeze
  let c := X64FallbackExec.consumer keys
  let trials ← (samples.zip keys).mapM fun (s,k) =>
    X64FallbackExec.exercise c app s k fun key => do
      let elf ← if live then compile key else saved s
      return (elf,none)
  let p := LLVM.Fallback.policy c (X64FallbackExec.offer trials)
  reconcile "x86-64" p keys (trials.map (·.result.sent)) (trials.map (·.result.row))
  let [_,scale,neutral] := trials | throw (IO.userError "missing native fallback")
  let some out := neutral.result.row.output | throw (IO.userError "neutral")
  composedReplay neutral.result.row.key "neutral" out.file (some neutral.proposal.1)
  for name in ["bits","lesser"] do
    let k ← freeze ⟨"x64llvm",name,.llvm,[]⟩
    require s!"{name}: same compilation inputs" (k.sources == neutral.result.row.key.sources)
    composedReplay k name neutral.proposal.1 none
  let k := scale.result.row.key
  let src : Oath.Source.Selection := ⟨.linux64,⟨[],[octets "example",octets "scale_probe"]⟩,[],
    k.sources.filter (·.1 != "package.blood")⟩
  let some sub := LLVM.Fallback.resolve k | throw (IO.userError "scale_probe")
  require "structural translation does not supply a missing source proof"
    (!composed.check src sub.bir [32,32,32])
  IO.println "Checked native Compose replay, fresh and cached, with a checked edit and structural retry"

end Native

section Web
open Oath.Wasm Oath.Wasm.LLVM.Fallback
open X64FallbackExec (bytes)

private structure Frozen where
  key : Key
  base : Baseline

private def freezeWeb (dir file name hash : String) : IO Frozen := do
  let path : System.FilePath := s!"Checks/wasm/{dir}"
  let text ← IO.FS.readFile (path / "release.hex")
  require s!"{name}: frozen release" (Oath.BIR.Pin.hex (Oath.sha256 text.toUTF8) == hash)
  let first::rows := text.trimAscii.toString.splitOn "\n" | throw (IO.userError name)
  let [row] := rows.filter (·.startsWith (name ++ " ")) | throw (IO.userError name)
  let _::bir::suffix := row.splitOn " " | throw (IO.userError name)
  require s!"{name}: empty edit batch" (suffix == [] || suffix == ["="])
  let link := (← unhex bir).data.toList.map UInt8.toNat
  let pair : GroundGate.Pair := ⟨link,link,[]⟩
  let leaf : GroundGate.Leaf := ⟨bytes name,bytes "identity",s!"{dir}.{name}",pair,pair⟩
  let files ← ["package.blood",file].mapM fun (n : String) => do
    return (n,(← IO.FS.readBinFile (path / n)).data.toList.map UInt8.toNat)
  let key : Key := ⟨GroundGate.wasm,bytes "wasm32 library; private memory",bytes "Blood 0.0.27",
    files,[name],[leaf]⟩
  return ⟨key,{bytes := (← unhex first).data.toList.map UInt8.toNat}⟩

private def binary (bs : Bytes) : ByteArray := ⟨(bs.map Nat.toUInt8).toArray⟩

private def buildWeb (cmd : String) (k : Key) : IO Bytes := IO.FS.withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let pkg := dir / "package"
  IO.FS.createDir pkg
  for (n,data) in k.sources do IO.FS.writeBinFile (pkg / n) (binary data)
  let marked := k.exports == ["neutral"]
  let file := dir / "release.wasm"
  let flags := if marked then #["--translation","--compare",(dir / "capture").toString,"--lto","off"]
    else #["--emit","cdylib","--lto","thin","-o",file.toString]
  let args : Array String := #["build",".","--release","--target",k.profile.triple,"--opt","3"] ++ flags
  discard <| IO.Process.run {
    cmd := if marked then cmd else "blood",args,cwd := some pkg,
    env := #[("BLOOD_DB",some (dir / "db").toString),("BLOOD_CACHE_DIR",some (dir / "cache").toString)]}
  let target := if marked then dir / "capture/optimized.wasm" else file
  return (← IO.FS.readBinFile target).data.toList.map UInt8.toNat

private def web (cmd : Option String) : IO Unit := do
  let cohort ← [("walk","loop.blood","mix","ce942ee7c5dcd8d094eca87f50fc68a3725effca6c065a6373491d090e49413e"),
    ("optimized","kernels.blood","scale_probe","c35fe90af779650d92027861005267ac94ed34a8dc25191ce854377fc64cfc5d"),
    ("llvm","neutral.blood","neutral","e7ffea3e2a1eed3494b68611a055673f0665488b4385ea5e1a57314380f68b86")].mapM
      fun (dir,file,name,hash) => freezeWeb dir file name hash
  let keys := cohort.map (·.key)
  let c : Consumer := {
    source := fun k => decide (k ∈ keys)
    baseline := fun k => (cohort.find? fun f => decide (f.key = k)).map (·.base)
    digest := fun bs => (Oath.sha256 (binary bs)).data.toList.map UInt8.toNat
    install := fun k _ bs => (validate bs).any fun m =>
      k.exports.all fun n => (m.exported (bytes n)).isSome }
  let proposals ← cohort.mapM fun f => do
    let bs ← match cmd with
      | some app => buildWeb app f.key
      | none => pure f.base.bytes
    require s!"{f.key.exports}: exact optimized module" (bs == f.base.bytes)
    return (f.key,bs)
  let offer : Offer := fun k => (proposals.find? fun pair => decide (pair.1 = k)).map (·.2,none)
  let trials ← keys.mapM fun k => do
    let report ← withBuild c k (fun key => pure (offer key)) fun path out => do
      if cmd.isSome then discard <| IO.Process.run {cmd := "wasm-validate",args := #[path.toString]}
      require "independent staged module" (recheck c.baseline k out.route out.file)
    let some out := report.row.output | throw (IO.userError s!"Wasm: {k.exports}")
    let some (bs,_) := offer k | throw (IO.userError "missing optimized proposal")
    require s!"{k.exports}: selected bytes" (if out.route = .llvm then out.file == bs else
      !fast c.baseline k bs none && out.file != bs &&
        (Oath.Wasm.LLVM.Fallback.emit k).any (·.1 == out.file))
    return report
  reconcile "Wasm" (policy c offer) keys (trials.map (·.sent)) (trials.map (·.row))

end Web

def tests (cmd : Option String) : IO Unit := do
  let live := (← IO.getEnv "OATH_X64_LLVM") == some "1"
  native live
  let app ← if (← IO.getEnv "OATH_WASM_TOOLS") == some "1" then do
      let path := (cmd.or (← IO.getEnv "OATH_BLOOD")).getD "../build/bin/blood-oath"
      pure (some (← IO.FS.realPath path).toString)
    else pure none
  web app
  IO.println "Audited both ledgers through EOF: LLVM loops, structural scale_probe and neutral, duplicate declines and late failures"
  if live then Forms.tests

end Checks.Acceptance
