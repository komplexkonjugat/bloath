import Checks.X64Fallback
import Checks.X64CallsExec

/- The consumer selects complete v33 Library links and empty edit
   batches before starting Blood. These are translation tests: selecting
   a fixture does not assert a source safety verdict for its program.
   Never load a saved ELF. Native mode builds from the frozen files. -/
namespace Checks.X64FallbackExec
open Oath.X64 Oath.X64.LLVM Oath.Ground
open GroundGate (Key Route)
open X64LLVMExec (Case sn)
set_option backward.match.sparseCases false

structure Sample where
  dir : String
  name : String
  route : Route
  calls : List Case

def samples : List Sample := [
  ⟨"x64llvm","twice",.llvm,X64LLVMExec.cases.filter (·.name == "twice")⟩,
  ⟨"x64loops","rotate",.llvm,[⟨"rotate",[17],.normal 136⟩]⟩,
  ⟨"x64calls","helper",.llvm,[⟨"helper",[9,25],.normal 11⟩]⟩,
  ⟨"x64calls","scale_probe",.structural,
    [(0,0x40000000),(127,0x40400000),(128,0x40800000)].map (fun (n,y) =>
      ⟨"scale_probe",[0x3f800000,0x40000000,n],.normal y⟩) ++
      [⟨"scale_probe",[0x3f800000,0x40000000,129],.trap 4⟩]⟩,
  ⟨"x64llvm","neutral",.structural,(List.range 4).map fun i =>
    ⟨"neutral",[sn,i],.normal Oath.BIR.Generic.FP.f32.nan⟩⟩]

def bytes (s : String) := (ascii s).map UInt8.toNat
def digest (elf : Bytes) := (Oath.sha256 ⟨elf⟩).data.toList.map UInt8.toNat
def contract := bytes "Linux ELF64 SysV; MXCSR=1f80; blood_last_trap_code; structural=blood_entry"

def freeze (s : Sample) : IO Key := do
  let inputs := match s.dir with
    | "x64llvm" => ["neutral.blood","package.blood","scalar.blood"]
    | "x64loops" => ["loops.blood","package.blood"]
    | _ => ["numbers.blood","package.blood"]
  let files ← inputs.mapM fun name => do
    let data ← IO.FS.readBinFile s!"Checks/{s.dir}/{name}"
    return (name,data.data.toList.map UInt8.toNat)
  let bir ← faultBytes s!"{s.dir}/{s.name}"
  let pair : GroundGate.Pair := ⟨bir,bir,[]⟩
  let leaf : GroundGate.Leaf := ⟨bytes s.name,bytes "identity","example." ++ s.name,pair,pair⟩
  return ⟨GroundGate.linux,contract,bytes "Blood 0.0.27",files,[s.name],[leaf]⟩

def consumer (keys : List Key) : Fallback.Consumer where
  source k := decide (k ∈ keys)
  digest := digest
  install k _ elf := decide (k.installation = contract) &&
    elf.extract 0 7 == #[127,69,76,70,2,1,1] && elf.u16 16 == some 3 && elf.u16 18 == some 62

def compile (k : Key) : IO Bytes := IO.FS.withTempDir fun dir => do
  let dir ← IO.FS.realPath dir
  let pkg := dir / "pkg"
  IO.FS.createDir pkg
  for (name,data) in k.sources do
    IO.FS.writeBinFile (pkg / name) ⟨(data.map Nat.toUInt8).toArray⟩
  let path := dir / "release.so"
  discard <| IO.Process.run {
    cmd := "blood",cwd := some pkg,env := #[("BLOOD_DB",some (dir / "db").toString)],
    args := #["build",".","--emit","cdylib","--release","--opt","3",
      "--target",k.profile.triple,"-o",path.toString]}
  return (← IO.FS.readBinFile path).data

def saved (s : Sample) : IO Bytes := match s.dir with
  | "x64llvm" => X64CallsExec.pinned X64LLVMExec.directory
      "8555ce7e5ee34ebb2c236a13c603b280ed1aa812c534bfd9a9d3268e02b2e049"
  | "x64loops" => X64LoopsExec.pinned "release"
      "00acd106b37f1afbe68a20aa4f2a090d6c83e91406a56527bd9e1459fc50aaa5"
  | _ => X64CallsExec.pinned X64CallsExec.directory
      "c49aba6edbb8adc416c134869ea23d7583732804ad243fcf8d8ad315049b11e3"

def probe (dir : System.FilePath) : IO String := do
  let app := (dir / "probe").toString
  let src := X64CallsExec.directory
  discard <| IO.Process.run {cmd := "cc",args := #["-O2","-Wall","-Wextra","-Werror",
    (src / "native.c").toString,(src / "probe.S").toString,"-ldl","-o",app]}
  return app

def dlopen (app : String) (s : Sample) (k : Key) (path : System.FilePath) (r : Route) : IO Unit := do
  let some root := Fallback.resolve k | throw (IO.userError s.name)
  let some abi := LLVM.select root.image root.symbol | throw (IO.userError "test ABI")
  let entry := if r = .llvm then s.name else "blood_entry"
  let params := s.calls.flatMap fun t => X64CallsExec.params abi {t with name := entry}
  let out ← IO.Process.run {cmd := app,args := (path.toString :: params).toArray}
  let lines := out.trimAscii.toString.splitOn "\n"
  require "fallback observation count" (!s.calls.isEmpty && lines.length == s.calls.length)
  for (t,line) in s.calls.zip lines do
    let some [word,code] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "probe output")
    let obs := TLS.observe ⟨0,false,code⟩ (word%2^abi.width)
    if s.name == "neutral" then
      require "sNaN quieted in arithmetic" (code == 0 && word != sn &&
        Structural.Numeric.allowed .f32 Oath.BIR.Generic.FP.f32.nan word)
    else require s!"{s.name} {t.args}: {line}" (decide (obs = some t.out))

structure Trial where
  proposal : Bytes × Option Hint
  result : Fallback.Report

-- A missing build is a legitimate fallback input, but it cannot count
-- as a successful test of a particular optimization or forced decline.
def exercise (c : Fallback.Consumer) (app : Option String) (s : Sample) (k : Key)
    (produce : Key → IO (Bytes × Option Hint)) : IO Trial := do
  let observed ← IO.mkRef none
  let result ← Fallback.withBuild c k (fun key => do
    let proposal ← produce key
    observed.set (some proposal)
    return some proposal) fun path artifact => do
      require s!"{s.name}: selected route" (decide (artifact.route = s.route))
      if let some bin := app then dlopen bin s k path artifact.route
  let some proposal ← observed.get | throw (IO.userError s!"{s.name}: missing optimized build")
  let some artifact := result.row.output | throw (IO.userError s!"{s.name}: publication or probe failed")
  require s!"{s.name}: selected bytes and receipt" (result.row.source &&
    decide (artifact.route = s.route ∧ artifact.installation = k.installation ∧
      artifact.digest = digest artifact.file) &&
    if s.route = .llvm then result.sent.isNone && artifact.file == proposal.1
    else decide (result.sent = some k) && !Fallback.fast k proposal.1 none &&
      artifact.file != proposal.1 && decide (Fallback.emit k = some (artifact.file,())))
  return ⟨proposal,result⟩

def offer (trials : List Trial) : Fallback.Offer := fun k =>
  (trials.find? fun t => decide (t.result.row.key = k)).map (·.proposal)

def controls (c : Fallback.Consumer) (app : Option String) (s : Sample) (t : Trial) : IO Unit := do
  let k := t.result.row.key
  let elf := t.proposal.1
  let name := ascii s.name
  let some e := LLVM.Target.read elf name | throw (IO.userError "twice entry")
  let some add := e.lines.find? fun l => Oath.X64.encode l.inst == [0x01,0xc9]
    | throw (IO.userError "twice add")
  let some pos := e.elf.layout.fileOffset add.pc 2 | throw (IO.userError "add offset")
  let edited := elf.setIfInBounds pos 0x29
  let some index := LLVM.regenerate edited name | throw (IO.userError "changed LLVM index")
  require "one-byte LLVM add/sub with regenerated index" (decide (index ≠ LLVM.hint e) &&
    !Fallback.fast k edited (some index) && !Fallback.fast k edited none)
  let forced ← exercise c app {s with route := .structural} k (fun _ => pure (edited,some index))
  let some slow := forced.result.row.output | throw (IO.userError "forced structural output")
  let some fast := t.result.row.output | throw (IO.userError "LLVM output")
  let other := slow.file.setIfInBounds 0x205a 0x29
  require "one-byte structural add/sub still decodes" (slow.file[0x205a]? == some 0x01 &&
    (decodeElf other Structural.DSO.name).isSome && !Fallback.structural k other ())
  for (trial,receipt,mutation) in [(t,fast,edited),(forced,slow,other)] do
    let st : Fallback.Stage := ⟨[Fallback.filename],none,receipt⟩
    let pass := Fallback.publish c k (offer [trial]) trial.result.sent.toList
    require "final file, regenerated digest, installation and clean destination" (pass st &&
      !pass {st with hint := some index} && !pass {st with entries := ["release.so"]} &&
      !pass {st with artifact := {receipt with file := mutation,digest := digest mutation}} &&
      !pass {st with artifact := {receipt with installation := []}})
  IO.FS.withTempDir fun dir => do
    IO.FS.writeBinFile (Fallback.stagedPath dir) ⟨slow.file⟩
    IO.FS.writeBinFile (dir / "rejected.so") ⟨edited⟩
    let some dirty ← Fallback.readStage c k .structural dir | throw (IO.userError "staging")
    require "rejected file alongside fresh DSO" (!Fallback.publish c k (offer [forced]) [k] dirty)
  let missing ← Fallback.withBuild c k (fun _ => pure none) (fun _ _ => pure ())
  require "absent LLVM file and changed rejected material yield the same result"
    (decide (missing.row = forced.result.row ∧ missing.sent = some k))
  let invoked ← IO.mkRef false
  let blocked ← Fallback.withBuild c {k with toolchain := []}
    (fun _ => do invoked.set true; return some t.proposal) (fun _ _ => invoked.set true)
  require "source gate before either build" (!blocked.row.source && blocked.sent.isNone &&
    blocked.row.output.isNone && !(← invoked.get))
  let bad := {k with exports := ["sibling"]}
  let failed ← Fallback.withBuild (consumer [bad]) bad (fun _ => pure none) (fun _ _ => invoked.set true)
  let late ← Fallback.withBuild {c with install := fun _ _ _ => false} k
    (fun _ => pure (some t.proposal)) (fun _ _ => invoked.set true)
  require "unresolved release and failed installation retain source verdict"
    (failed.row.source && decide (failed.sent = some bad) && failed.row.output.isNone &&
      late.row.source && late.sent.isNone && late.row.output.isNone && !(← invoked.get))

def suite (app : Option String) : IO Unit := do
  let keys ← samples.mapM freeze
  let frozen := [keys.take 3,keys.drop 3]
  let c := consumer keys
  let trials ← (samples.zip keys).mapM fun (s,k) =>
    exercise c app s k fun key => do
      let elf ← if app.isSome then compile key else saved s
      let index := if s.name == "helper" then Calls.regenerate elf (ascii s.name)
                   else LLVM.regenerate elf (ascii s.name)
      return (elf,index)
  let sent := [trials.take 3,trials.drop 3].map fun ts => ts.filterMap (·.result.sent)
  let log := trials.map (·.result.row)
  let p := Fallback.policy c (offer trials)
  let first:: _ := trials | throw (IO.userError "missing trials")
  let [_,[a,b]] := sent | throw (IO.userError "missing structural attempts")
  require "ordered publication through EOF" (Ledger.deliver p frozen sent log &&
    !Ledger.deliver p frozen [[],[a,a]] log && !Ledger.deliver p frozen [[],[b,a]] log &&
    !Ledger.deliver p frozen sent log.dropLast && !Ledger.deliver p frozen sent log.reverse)
  let s :: _ := samples | throw (IO.userError "missing samples")
  controls c app s first
  if app.isSome then
    IO.println "Compared 16 dlopen calls: LLVM scalar, loops and calls; structural grouped SIMD, sNaN and forced decline"
  else IO.println "Checked both x86-64 routes, ordered fallback, clean staging, installation and file mutations"

def tests : IO Unit := do
  require "ledger boundaries and rejected substitutions"
    (X64Fallback.ordering && X64Fallback.failures && X64Fallback.substitutions)
  suite none
  if (← IO.getEnv "OATH_X64_LLVM") == some "1" then
    IO.FS.withTempDir fun dir => do suite (some (← probe dir))

end Checks.X64FallbackExec
