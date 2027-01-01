import Checks.WasmFallback
import Checks.Arrays
import Checks.Translator
import Oath.BIR.Pin

/- Freeze the original translation inputs before invoking any producer.
   The test consumer authorizes individual captured links with empty edit
   batches. It makes no source safety claim. With the CLI and Wasm tools,
   also rebuild all three packages from these files and check the actual
   installed exports in V8 against the v33 interpreter. -/
namespace Checks.Wasm.Fallback
open Oath.Wasm Oath.Wasm.LLVM Oath.Wasm.LLVM.Fallback Oath.Ground
open GroundGate (Key Route)
open Oath.BIR.Opt.Release (Arg)
open Oath.BIR.Generic (FP)
set_option backward.match.sparseCases false

private def raw (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def binary (bs : Bytes) : ByteArray := ⟨(bs.map Nat.toUInt8).toArray⟩
private def digest (bs : Bytes) := (Oath.sha256 (binary bs)).data.toList.map UInt8.toNat
private def loadBytes (path : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile path).data.toList.map UInt8.toNat

private def contract := raw "wasm32 library; native LLVM or structural i64 words; private memory"
private def signaling := 0x7f800123
private def one := 0x3f800000

private structure Sample where
  dir : String
  name : String
  route : Route
  inputs : List (List Arg)

private def samples : List Sample := [
  ⟨"llvm","plus",.llvm,[[.word one,.word 0x40000000]]⟩,
  ⟨"walk","mix",.llvm,[[.word 16]]⟩,
  ⟨"optimized","branch",.llvm,[[.word 4]]⟩,
  ⟨"optimized","bulk",.llvm,[[.word 3]]⟩,
  ⟨"optimized","score",.llvm,[[.word 0x40400000,.word 0x3fc00000]]⟩,
  ⟨"optimized","scale_probe",.structural,
    [[.view 1048584 [0,0xfffffff4,0],.word one],
     [.view 4096 [one,0x40000000,0x40400000],.word one]]⟩,
  ⟨"llvm","neutral",.structural,[[.word signaling]]⟩]

private structure Frozen where
  sample : Sample
  key : Key
  base : Baseline
  ordinal : Nat

private def freeze (s : Sample) : IO Frozen := do
  let (file,skip,pin) := match s.dir with
    | "llvm" => ("neutral.blood",0,"e7ffea3e2a1eed3494b68611a055673f0665488b4385ea5e1a57314380f68b86")
    | "walk" => ("loop.blood",2,"ce942ee7c5dcd8d094eca87f50fc68a3725effca6c065a6373491d090e49413e")
    | _ => ("kernels.blood",0,"c35fe90af779650d92027861005267ac94ed34a8dc25191ce854377fc64cfc5d")
  let dir : System.FilePath := s!"Checks/wasm/{s.dir}"
  let files ← ["package.blood",file].mapM fun (name : String) => do return (name,← loadBytes (dir / name))
  let text ← IO.FS.readFile (dir / "release.hex")
  require "frozen release capture" (Oath.BIR.Pin.hex (Oath.sha256 text.toUTF8) == pin)
  let first::rows := text.trimAscii.toString.splitOn "\n" | throw (IO.userError s.dir)
  let [(row,i)] := ((rows.drop skip).zipIdx).filter (fun x => x.1.startsWith (s.name ++ " "))
    | throw (IO.userError s.name)
  let _::bir::tail := row.splitOn " " | throw (IO.userError "release link")
  require "empty batch" (tail == [] || tail == ["="])
  let b := (← unhex bir).data.toList.map UInt8.toNat
  let pair : GroundGate.Pair := ⟨b,b,[]⟩
  let leaf : GroundGate.Leaf := ⟨raw s.name,raw "identity",s.dir ++ "." ++ s.name,pair,pair⟩
  let k : Key := ⟨GroundGate.wasm,contract,raw "Blood 0.0.30",files,[s.name],[leaf]⟩
  let bs := (← unhex first).data.toList.map UInt8.toNat
  let base : Baseline := match s.name with
    | "branch" => ⟨bs,806706101,raw "__blood_last_trap_ptr",1050312,.memory {owner := 1}⟩
    | "bulk" => {bytes := bs,permission := .memory {stack := ⟨1048064,1048576⟩}}
    | _ => {bytes := bs}
  return ⟨s,k,base,i⟩

private def consumer (xs : List Frozen) : Consumer where
  source k := xs.any fun f => decide (f.key = k)
  baseline k := (xs.find? fun f => decide (f.key = k)).map (·.base)
  digest := digest
  install k _ bs := k.installation == contract && (validate bs).any fun m =>
    k.exports.all fun name => (m.exported (raw name)).isSome

-- The marked package uses the translation driver. Check the original
-- and candidate links as well as both modules, independently of the
-- translation verdict of the larger package. Other packages are stock.
private def produce (app : String) (f : Frozen) (k : Key) : IO Bytes := IO.FS.withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let pkg := dir / "pkg"
  IO.FS.createDir pkg
  for (name,data) in k.sources do
    IO.FS.writeBinFile (pkg / name) (binary data)
  let out := dir / "compare"
  let flags := #["--release","--target",k.profile.triple,"--opt","3"]
  let env := #[("BLOOD_DB",some (dir / "db").toString),
    ("BLOOD_CACHE_DIR",some (dir / "cache").toString),("TMPDIR",some dir.toString)]
  if f.sample.dir == "llvm" then
    discard <| IO.Process.run {
      cmd := app,cwd := some pkg,env := env,
      args := #["build",".","--translation","--compare",out.toString,"--lto","off"] ++ flags}
    let [l] := k.leaves | throw (IO.userError "release leaf")
    for (name,b) in [("original",l.verified.original),("candidate",l.verified.candidate),
        ("release",l.release.original),("optimized",l.release.candidate)] do
      require s!"live {f.sample.name} {name} link"
        ((← loadBytes (out / s!"{f.ordinal}-{name}.bir")) == b)
    require "live baseline" ((← loadBytes (out / "baseline.wasm")) == f.base.bytes)
    loadBytes (out / "optimized.wasm")
  else
    let file := dir / "release.wasm"
    discard <| IO.Process.run {
      cmd := "blood",cwd := some pkg,env := env,
      args := #["build",".","--emit","cdylib","--lto","thin","-o",file.toString] ++ flags}
    loadBytes file

private def sourceResult (s : Subject) (args : List Arg) : Option Nat := do
  let m := s.image
  let e ← if Structural.Complete.Fold.signature m s.symbol then
      some (Structural.Complete.Fold.entry m.entry s.symbol)
    else Oath.BIR.Opt.Release.exportAt m (m.entry,s.symbol)
  guard (e.valid .web args)
  let go := fun mode => Arrays.drive m.image.code s.bir.length (e.start args mode)
  let (.stop a (.returned (.word x)),_) ← go .contract | none
  let (.stop b (.returned (.word y)),_) ← go .frozen | none
  guard (x == y && a.id == e.id && b.id == e.id && a.saved.isEmpty && b.saved.isEmpty)
  return x

private def machine (s : Subject) (r : Route) (bs : Bytes) (args : List Arg) : Option Nat := do
  let start ← match r with
    | .llvm => do (← ABI.bind s.image s.symbol).invoke bs args
    | .structural => do
      let mut mem ← (← Instance.create (← validate bs)).memory
      for arg in args do
        if let .view ptr xs := arg then
          for (x,i) in xs.zipIdx do mem ← mem.store (ptr+4*i) 4 x
      Structural.Complete.startWith bs s.symbol mem (Loops.words args)
  let t ← run s.bir.length start
  let .returned [v] := t.control | none
  guard (!t.store.poisoned && t.store.globals == start.store.globals)
  return v.bits

private def script := "
const [file,name,route,ns,words] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('fs').readFileSync(file));
const e = new WebAssembly.Instance(mod).exports;
const args = JSON.parse(ns), xs = JSON.parse(words);
if (xs.length) new Uint32Array(e.memory.buffer,args[0],xs.length).set(xs);
const v = route === 'raw' ? Number(e[name](...args.map(BigInt))) : e[name](...args);
if (xs.length && xs.some((x,i) => x !== new Uint32Array(e.memory.buffer,args[0],xs.length)[i]))
  throw new Error('changed input slice');
console.log(v >>> 0);
"

private def node (path : System.FilePath) (name : String) (r : Route) (args : List Arg) : IO Nat := do
  let words := args.flatMap fun | .view _ xs => xs | .word _ => []
  let abi := if r = .structural then "raw" else "native"
  let out ← IO.Process.run {cmd := "node",args := #["-e",script,path.toString,name,abi,
    toString (Loops.words args),toString words]}
  let some x := out.trimAscii.toString.toNat? | throw (IO.userError out)
  return x

private def wabt (path : System.FilePath) : IO Unit := do
  discard <| IO.Process.run {cmd := "wasm-validate",args := #[path.toString]}

private def observe (external : Bool) (f : Frozen) (path : System.FilePath)
    (out : Ledger.Seal Bytes) : IO Unit := do
  let some s := resolve f.key | throw (IO.userError f.sample.name)
  if external then wabt path
  for args in f.sample.inputs do
    let some expected := sourceResult s args | throw (IO.userError "source")
    let some got := machine s out.route out.file args | throw (IO.userError "target")
    require s!"{s.name} source and machine" (got == expected)
    if external then
      let actual ← node path s.name out.route args
      if s.name == "neutral" then
        require "V8 quieted the signaling input" (expected == FP.f32.nan && actual != signaling &&
          permits .f32 .f32 expected actual (fun _ => canonicalPair .f32 signaling one))
      else require s!"V8 {s.name} result" (actual == expected)

private structure Trial where
  proposal : Bytes × Option Sidecar
  result : Report

private def offer (ts : List Trial) : Offer := fun k =>
  (ts.find? fun t => decide (t.result.row.key = k)).map (·.proposal)

private def exercise (c : Consumer) (external : Bool) (f : Frozen)
    (producer : Key → IO Bytes) : IO Trial := do
  let observed ← IO.mkRef none
  let failure ← IO.mkRef ""
  let result ← withBuild c f.key (fun k => do
    try
      let bs ← producer k
      let some s := resolve k | throw (IO.userError "resolution")
      let some h := hints [f.base.target s] bs | throw (IO.userError "producer index")
      observed.set (some (bs,some h))
      return some (bs,some h)
    catch e => failure.set e.toString; throw e) fun path out => do
      try
        require "selected route" (decide (f.sample.route = out.route))
        observe external f path out
      catch e => failure.set e.toString; throw e
  let why ← failure.get
  let some proposal ← observed.get | throw (IO.userError s!"producer {f.sample.name}: {why}")
  let some out := result.row.output | throw (IO.userError s!"publish {f.sample.name}: {why}")
  require s!"{f.sample.name} publication" (result.row.source &&
    decide (out.route = f.sample.route ∧ out.digest = digest out.file ∧ out.installation = contract) &&
    if out.route = .llvm then result.sent.isNone && out.file == proposal.1
    else decide (result.sent = some f.key) && out.file != proposal.1 &&
      !fast c.baseline f.key proposal.1 none &&
      (LLVM.Fallback.emit f.key).any (fun pair => pair.1 == out.file && structural f.key out.file pair.2))
  return ⟨proposal,result⟩

private def controls (c : Consumer) (external : Bool) (f : Frozen) (t : Trial) : IO Unit := do
  let k := f.key
  let some s := resolve k | throw (IO.userError "plus link")
  let some accepted := t.result.row.output | throw (IO.userError "plus receipt")
  -- Change f32.add to f32.sub. The type and byte length of each file
  -- stay the same. Recompute the index and digest for the changed file.
  let edited := accepted.file.set 0xfe5 0x93
  let some changedHint := hints [f.base.target s] edited | throw (IO.userError "changed hint")
  require "declined operation and stale hint" (accepted.file[0xfe5]? == some 0x92 &&
    decide (some changedHint ≠ t.proposal.2) && !fast c.baseline k edited none &&
    !fast c.baseline k edited (some changedHint) && !fast c.baseline k accepted.file (some changedHint))
  let forced ← exercise c external {f with sample := {f.sample with route := .structural}}
    (fun _ => pure edited)
  let some slow := forced.result.row.output | throw (IO.userError "forced receipt")
  let pos := slow.file.idxOf 0x92
  let other := slow.file.set pos 0x93
  require "structural operation" ((slow.file.drop (pos-1)).take 3 == [0xbe,0x92,0xbc] &&
    !structural k other .registers)
  for (trial,out,mutation) in [(t,accepted,edited),(forced,slow,other)] do
    let pass := publish c k (offer [trial]) trial.result.sent.toList
    let st : Stage := ⟨[filename],none,out⟩
    require "stale sidecar, receipt and installation" (pass st && !pass {st with hint := some changedHint} &&
      !pass {st with artifact := {out with digest := []}} &&
      !pass {st with artifact := {out with installation := []}})
    IO.FS.withTempDir fun dir => do
      let path := stagedPath dir
      IO.FS.writeBinFile path (binary mutation)
      if external then wabt path
      let some changed ← readStage c k out.route dir | throw (IO.userError "reading changed module")
      require "valid changed file and fresh digest" ((validate mutation).isSome &&
        changed.artifact.digest == digest mutation && !recheck c.baseline k out.route mutation &&
        !pass changed)
  IO.FS.withTempDir fun dir => do
    let path := stagedPath dir
    IO.FS.writeBinFile path (binary slow.file)
    IO.FS.writeBinFile (dir / "rejected.wasm") (binary edited)
    let some dirty ← readStage c k .structural dir | throw (IO.userError "dirty stage")
    require "extra output" (!publish c k (offer [forced]) [k] dirty)
    IO.FS.withTempDir fun empty => do
      discard <| IO.Process.run {cmd := "ln",args := #["-s",(← IO.FS.realPath path).toString,
        (stagedPath empty).toString]}
      require "symlink to exact module" ((← readStage c k .structural empty).isNone)
  let missing ← withBuild c k (fun _ => pure none) (fun _ _ => pure ())
  let stale ← withBuild c k (fun _ => pure (some (accepted.file,some changedHint))) (fun _ _ => pure ())
  require "zero carryover" (decide (missing.row = forced.result.row ∧ stale.row = missing.row ∧
    missing.sent = some k ∧ stale.sent = some k))
  let invoked ← IO.mkRef false
  let blocked ← withBuild c {k with toolchain := []}
    (fun _ => do invoked.set true; return some t.proposal) (fun _ _ => invoked.set true)
  require "source gate before producer" (!blocked.row.source && blocked.sent.isNone &&
    blocked.row.output.isNone && !(← invoked.get))
  let bad := {k with exports := ["sibling"]}
  let failed ← withBuild (consumer [{f with key := bad}]) bad (fun _ => pure (some t.proposal))
    (fun _ _ => invoked.set true)
  let late ← withBuild {c with install := fun _ _ _ => false} k (fun _ => pure (some forced.proposal))
    (fun _ _ => invoked.set true)
  require "failed emission and failed structural installation" (failed.row.source &&
    decide (failed.sent = some bad) && failed.row.output.isNone && late.row.source &&
    decide (late.sent = some k) && late.row.output.isNone && !(← invoked.get))

def tests (cmd : Option String) : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let app ← if external then cmd.mapM fun path => do return (← IO.FS.realPath path).toString
    else pure none
  require "declined structural output" failure
  let cases ← samples.mapM freeze
  let keys := cases.map (·.key)
  let frozen := [keys.take 5,keys.drop 5]
  let c := consumer cases
  let trials ← cases.mapM fun f => exercise c external f fun k => do
    let bs ← match app with
      | some bin => produce bin f k
      | none => pure f.base.bytes
    require s!"{f.sample.name} actual LLVM file" (bs == f.base.bytes)
    if f.sample.name == "scale_probe" then
      let some [(_,body)] := hints [{symbol := raw f.sample.name}] bs
        | throw (IO.userError "grouped SIMD")
      let ops := body.body.ops
      require "two turns and tail" ((ops.filter fun op => op matches .access 0x2a _).length == 3 &&
        (ops.filter fun op => op matches .simd 0x44 _).length == 3 &&
        ops.any (fun op => op matches .loop _) && !Optimized.supported ops)
    if external && f.sample.name == "neutral" then
      IO.FS.withTempDir fun dir => do
        let path := dir / "neutral.wasm"
        IO.FS.writeBinFile path (binary bs)
        wabt path
        require "LLVM elided arithmetic on sNaN" ((← node path "neutral" .llvm [.word signaling]) == signaling)
    return bs
  let sent := [trials.take 5,trials.drop 5].map fun ts => ts.filterMap (·.result.sent)
  let log := trials.map (·.result.row)
  let p := policy c (offer trials)
  let [[],[a,b]] := sent | throw (IO.userError "missing declines")
  require "complete ordered ledger" (Ledger.deliver p frozen sent log &&
    !Ledger.deliver p frozen [[],[a,a]] log && !Ledger.deliver p frozen [[],[b,a]] log &&
    !Ledger.deliver p frozen [[],[a]] log && !Ledger.deliver p frozen sent log.dropLast &&
    !Ledger.deliver p frozen sent log.reverse)
  let first::_ := cases | throw (IO.userError "no keys")
  let trial::_ := trials | throw (IO.userError "no trials")
  controls c external first trial
  IO.println "Checked both Wasm routes, ordered fallback, clean staging, installation and file changes"
  if app.isSome then
    IO.println "Compared live Wasm in V8: LLVM scalar, loop, calls, bulk memory and SIMD; structural slice fold, sNaN and forced decline"

end Checks.Wasm.Fallback
