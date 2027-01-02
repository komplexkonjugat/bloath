import Checks.X64FallbackExec
import Oath.BIR.Pin
import Oath.X64.Replay.Validate
import Oath.Wasm.Replay.Validate
import Lean.Data.Json

/- Exercise the same consumer selection through the two installed CLIs.
   The test produces offers from fresh links. Only the fallback drivers
   choose the routes, before the pins and deliveries are written. -/
namespace Checks.AcceptanceGates
open Oath
open Ground.GroundGate (Key Route Pair)
open Oath.Source (bytes)
open System (FilePath)

private structure Sample where
  name : String
  code : String
  width : Nat
  args : List Nat
  result : Nat
  expected : Route

private def word32 (name body : String) (args : List Nat) (result : Nat) (route : Route) : Sample :=
  ⟨name,s!"namespace example\n@oath @export(\"{name}\")\npub fn {name}{body}\n",32,args,result,route⟩

-- The larger array and slice loops are exercised by Checks.Acceptance.
-- Keep this SIMD probe inside the public word ABI on both targets.
private def samples : List Sample := [
  word32 "lesser" "(x: u32, y: u32) -> u32 { if x < y { return x }; y }" [27,19] 19 .llvm,
  word32 "neutral" "(x: u32) -> u32 { (std.f32.from_bits(x) * 1.0).to_bits() }"
    [X64LLVMExec.sn] BIR.Generic.FP.f32.nan .structural,
  word32 "scale_probe" "(a: u32, b: u32) -> u32 {
    let x = std.f32.from_bits(a)
    let k = std.f32.from_bits(b)
    let xs = std.simd.f32x4.from_array([x,1.0,2.0,3.0])
    let ys = xs * std.simd.f32x4.splat(k)
    std.simd.f32x4.select(ys > xs, ys, xs).reduce_add().to_bits()
}" [0x40800000,0x40000000] 0x41a00000 .structural]

private def read (path : FilePath) : IO (List Nat) := do
  return (← IO.FS.readBinFile path).data.toList.map UInt8.toNat

private def raw (b : List Nat) : ByteArray := ⟨(b.map Nat.toUInt8).toArray⟩
private def digest (b : List Nat) := (sha256 (raw b)).data.toList.map UInt8.toNat

private def selected {α : Type} [BEq α] (c : Sample) (k : Key) (offer : α)
    (decision : Ground.GroundFallback.Decision α) : IO (α × Option α) := do
  let some (route,out) := decision.output | throw (IO.userError s!"{c.name}: no validated image")
  let retry := decide (route = .structural)
  require s!"{c.name}: wrong route, retry key or image" (decision.source && decide (route = c.expected) &&
    decide (decision.sent = if retry then some k else none) && ((out != offer) == retry))
  return (out,if retry then some offer else none)

private def writeBundle (dir : FilePath) (target : String) (s : Source.Selection)
    (selection toolchain contract : List Nat) (v r : Pair) (plan : List Nat)
    (images : List (String × ByteArray)) : IO Unit := do
  let [(descriptor,manifest)] := s.descriptors | throw (IO.userError "manifest")
  let [(_,src)] := s.sources | throw (IO.userError "source")
  require "package descriptor" (descriptor == "package.blood")
  for part in ["pin","bundle"] do
    let path := dir / s!"{target}-{part}"
    IO.FS.createDir path
    for (name,data) in [("selection",selection),("toolchain",toolchain),("installation",contract),
        ("source.0",manifest),("source.1",src),("batch",[]),("original.bir",v.original),
        ("edited.bir",v.candidate),("release.bir",r.original),("optimized.bir",r.candidate)] do
      IO.FS.writeBinFile (path / name) (raw data)
    for (name,image) in images do IO.FS.writeBinFile (path / name) image
    if part == "bundle" then IO.FS.writeBinFile (path / "safety.plan") (raw plan)

private def blood (cmd replay : String) (dir : FilePath) (args : Array String) :=
  IO.Process.run {cmd,args,cwd := some dir,env := #[("OATH_REPLAY",some replay)]}

private def proposal (cmd replay : String) (dir : FilePath) (name code : String) (ws : List Nat) :
    IO (X64.Replay.Pin × List Nat) := do
  let manifest := "Package { name: \"example\", ffi: Ffi { symbols: [\"" ++ name ++ "\"] } }\n"
  let file := name ++ ".blood"
  let s : Source.Selection := ⟨.linux64,⟨bytes "example",[bytes "example",bytes name]⟩,
    [("package.blood",bytes manifest)],[(file,bytes code)]⟩
  IO.FS.writeFile (dir / "package.blood") manifest
  IO.FS.writeFile (dir / file) code
  discard <| blood cmd replay dir #["goals",".",name,"--safety","--plan-out","plan"]
  let host ← read (dir / "plan/original.bir")
  let plan ← read (dir / "plan/safety.plan")
  let v : Pair := ⟨host,host,[]⟩
  discard <| blood cmd replay dir #["build",".","--release","--opt","3","-o","offer.so"]
  let offer := (← IO.FS.readBinFile (dir / "offer.so")).data
  return (⟨s,[],name,ws,X64.Replay.compiler,none,⟨v,v⟩,X64.Replay.contract,.llvm,offer,none⟩,plan)

private def nativeGate (pin : X64.Replay.Pin) (plan : List Nat) :=
  let reader : X64.Replay.Reader := Oath.BIR.Pin.referenceHash
  X64.Replay.sourceGate X64.Replay.composed reader pin (.safety ⟨plan,none⟩)

private def nativeBundle (dir : FilePath) (p : X64.Replay.Pin) (plan : List Nat) : IO Unit := do
  let route := if p.route = .llvm then "llvm" else "structural"
  let bits := String.intercalate "," (p.widths.map toString)
  let header := s!"native-ground-v1\ncompose\nexample:example.{p.symbol}\n{p.symbol}\n{bits}\n{route}\nsafety\npackage.blood\n{p.symbol}.blood\n"
  let images := ("entry.so",ByteArray.mk p.file) :: p.declined.toList.map fun b => ("declined.so",ByteArray.mk b)
  writeBundle dir "native" p.source (bytes header) p.toolchain p.installation
    p.links.verified p.links.release plan images

private def native (dir : FilePath) (c : Sample) (pin : X64.Replay.Pin) (plan : List Nat) :
    IO X64.Replay.Pin := do
  let gate := nativeGate pin plan
  let result := X64.LLVM.Fallback.build (X64.Replay.consumer pin X64FallbackExec.digest gate).source
    pin.key pin.offer
  let (file,declined) ← selected c pin.key pin.file result
  let p := {pin with file,declined,route := c.expected}
  nativeBundle dir p plan
  return p

private def web (dir : FilePath) (c : Sample) (s : Source.Selection) (ws : List Nat)
    (v : Pair) (plan : List Nat) : IO Wasm.Replay.Pin := do
  let r : Pair := ⟨← read (dir / "web/0-release.bir"),← read (dir / "web/0-optimized.bir"),[]⟩
  let offer ← read (dir / "web/optimized.wasm")
  let pin : Wasm.Replay.Pin := ⟨s,c.name,ws,Wasm.Replay.compiler,none,⟨v,r⟩,Wasm.Replay.contract,
    .llvm,← read (dir / "web/baseline.wasm"),offer,none⟩
  let reader : Wasm.Replay.Reader := Oath.BIR.Pin.referenceHash
  let gate := Wasm.Replay.sourceGate Wasm.Replay.composed reader pin (.safety ⟨plan,none⟩)
  let result := Wasm.LLVM.Fallback.build (Wasm.Replay.consumer pin digest gate).source
    pin.base pin.key pin.offer
  let (file,declined) ← selected c pin.key offer result
  let p := {pin with file,declined,route := c.expected}
  let images := ("baseline.wasm",raw p.baseline) :: ("entry.wasm",raw file) ::
    declined.toList.map fun b => ("declined.wasm",raw b)
  writeBundle dir "wasm" s (p.selection "compose") p.toolchain p.installation v r plan images
  IO.FS.writeBinFile (dir / "wasm-bundle/digests") (raw (p.measure "compose" digest).flatten)
  return p

-- Load only freshly built and independently replayed files. A signaling
-- NaN must quiet, without fixing any of the permitted payload bits.
private def execute (dir : FilePath) (c : Sample) (p : X64.Replay.Pin) : IO Unit := do
  let call : X64LLVMExec.Case := ⟨c.name,c.args,.normal c.result⟩
  X64FallbackExec.dlopen (← X64FallbackExec.probe dir) ⟨"",c.name,p.route,[call]⟩
    p.key (dir / "out/entry.so") p.route
  let script := "
const [file,name,route,width,...ns] = process.argv.slice(1);
const m = new WebAssembly.Module(require('fs').readFileSync(file));
const f = new WebAssembly.Instance(m).exports[name];
const args = route === 'structural' || width === '64' ? ns.map(BigInt) : ns.map(Number);
console.log(BigInt.asUintN(Number(width), BigInt(f(...args))).toString());"
  let modulePath := (dir / "out/entry.wasm").toString
  discard <| IO.Process.run {cmd := "wasm-validate",args := #[modulePath]}
  let run := fun file route =>
    IO.Process.run {cmd := "node",args := #["-e",script,file,c.name,route,toString c.width] ++
      (c.args.map toString).toArray}
  let route := if p.route = .structural then "structural" else "llvm"
  let text ← run modulePath route
  let some word := text.trimAscii.toString.toNat? | throw (IO.userError text)
  if c.name == "neutral" then
    let fast ← run (dir / "web/optimized.wasm").toString "llvm"
    require "Wasm: skipped multiply versus quiet NaN"
      (fast.trimAscii.toString.toNat? == some X64LLVMExec.sn && (word &&& 0x7fc00000) == 0x7fc00000)
  else require s!"Wasm: {c.name} returned {word}" (word == c.result)

-- Replace the first unsigned right shift with a left shift. Match the
-- supplied file and pin and refresh measurements, so replay must check
-- the changed instructions against the selected link.
private def changedShift (dir : FilePath) (replay : String) (a : X64.Replay.Pin)
    (b : Wasm.Replay.Pin) : IO Unit := do
  require "expected structural shifts" (a.file.extract 0x2087 0x208a == #[0x48,0xd3,0xe8] &&
    b.file[0xc3]? == some 0x88)
  let x := {a with file := a.file.setIfInBounds 0x2089 0xe0}
  let w := {b with file := b.file.set 0xc3 0x86}
  require "preserved instruction and body indices" (a.index.isSome && x.index == a.index &&
    b.index.isSome && w.index == b.index)
  for (arch,file,old,new) in [("native","entry.so",ByteArray.mk a.file,ByteArray.mk x.file),
      ("wasm","entry.wasm",raw b.file,raw w.file)] do
    for part in ["pin","bundle"] do
      IO.FS.writeBinFile (dir / s!"{arch}-{part}" / file) new
    if arch == "wasm" then
      IO.FS.writeBinFile (dir / "wasm-bundle/digests") (raw (w.measure "compose" digest).flatten)
    for extra in [#[],#["--cached"]] do
      let args := #[s!"--{arch}-ground",s!"{arch}-pin",s!"{arch}-bundle"] ++ extra
      let bad ← IO.Process.output {cmd := replay,args,cwd := some dir}
      require s!"altered {file}" (bad.exitCode == 1 && bad.stderr.startsWith "REJECTED")
    for part in ["pin","bundle"] do
      IO.FS.writeBinFile (dir / s!"{arch}-{part}" / file) old
  IO.FS.writeBinFile (dir / "wasm-bundle/digests") (raw (b.measure "compose" digest).flatten)

private def exercise (cmd replay : String) (c : Sample) : IO Unit := IO.FS.withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let ws := c.args.map fun _ => c.width
  let (pin,plan) ← proposal cmd replay dir c.name c.code ws
  let s := pin.source
  let v := pin.links.verified
  let wrong := c.args.map fun _ => if c.width == 64 then 32 else 64
  require s!"{c.name}: wrong ABI" (!Wasm.Replay.checkCompose s v.original wrong &&
    !X64.Replay.checkCompose s v.original wrong)
  discard <| blood cmd replay dir #["build",".","--release","--opt","3","--target","wasm32-unknown-unknown",
    "--translation","--compare","web","--lto","off"]
  let a ← native dir c pin plan
  let b ← web dir c s ws v plan
  let text ← blood cmd replay dir #["build",".","-o","out","--json","--require-translation","x86_64",
    "native-pin","native-bundle","--require-translation","wasm32","wasm-pin","wasm-bundle"]
  let report ← IO.ofExcept (Lean.Json.parse text)
  let receipt ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "out/translation.json")))
  let targets ← IO.ofExcept (receipt.getObjValAs? (List Lean.Json) "targets")
  let route := if a.route = .llvm then "llvm" else "structural"
  require s!"{c.name}: both validated files installed"
    ((report.getObjValAs? String "verdict").toOption == some "BUILT" &&
     (report.getObjVal? "translation").toOption == some receipt && targets.length == 2 &&
     (targets.all fun t => (t.getObjValAs? String "route").toOption == some route &&
       (t.getObjValAs? String "status").toOption == some "VALIDATED") &&
     (← IO.FS.readBinFile (dir / "out/entry.so")).data == a.file &&
     (← read (dir / "out/entry.wasm")) == b.file && (← (dir / "out").readDir).size == 5)
  if c.name == "fold_bits" then changedShift dir replay a b
  for arch in ["native","wasm"] do
    let args := #[s!"--{arch}-ground",s!"{arch}-pin",s!"{arch}-bundle"]
    for (mode,extra) in [("fresh",#[]),("cached",#["--cached"])] do
      let text ← IO.Process.run {cmd := replay,args := args ++ extra,cwd := some dir}
      require s!"independent {mode} replay" (text == s!"CHECKED {arch}-ground {c.name} {route} {mode}\n")
    if arch == "wasm" then
      IO.FS.writeBinFile (dir / "wasm-bundle/digests") (raw (b.measure "numeric" digest).flatten)
    else IO.FS.writeFile (dir / "native-bundle/safety.plan") ""
    let bad ← IO.Process.output {cmd := replay,args := args.push "--cached",cwd := some dir}
    require "changed plan or selection digest" (bad.exitCode == 1 && bad.stderr.startsWith "REJECTED")
  execute dir c a
  IO.println s!"Checked dual-target compose build, replay and execution: {c.name} {route}"

-- Delay the pure decisions too: constructing `require label verdict`
-- before reading the clock would time only the final assertion.
@[noinline] private def timed (label : String) (run : Unit → IO Unit)
    (limit := 2_000_000_000) : IO Unit := do
  let start ← IO.monoNanosNow
  run ()
  let elapsed := (← IO.monoNanosNow) - start
  require s!"{label} took {elapsed} ns" (elapsed < limit)
  IO.println s!"Checked {label} in {elapsed} ns"

-- The same shared subtraction chain as the linked LLVM check below.
-- Exercise both pure traversals even on hosts without the target tools.
private def sharedTerms : IO Unit := do
  let steps := List.range 30
  let wasm := steps.foldl (fun (a : Wasm.LLVM.E) i =>
    .bin (.sub 64) a (.bin (.xor 64) a (.num (i+1)))) (.param 64 0)
  let native := steps.foldl (fun (a : X64.LLVM.Expr) i =>
    .bin .sub 64 a (.bin .xor 64 a (.lit (i+1)))) (.arg 0 64)
  timed "dag_sub_30 Wasm E.hi" (fun _ =>
    require "word bound" (wasm.hi == 2^64-1)) 1_000_000_000
  timed "dag_sub_30 X64 norm" (fun _ =>
    require "normalized subtraction" (decide (X64.LLVM.Loops.norm native = native))) 1_000_000_000

-- Each side uses the preceding word twice. The unequal suffix forces a
-- comparison of the entire independently allocated prefix before refusal.
private def twins (n : Nat) (extra := "") :=
  let steps := (List.range n).map fun i =>
    s!"a = a ^ (a >> {i+1})\nb = b ^ (b >> {i+1})\n"
  "let b = x\n" ++ String.join steps ++ extra ++ "(a ^ b) >> 1"

private def sharedNative (cmd replay : String) : IO Unit := do
  let sub := (List.range 30).map fun i => s!"a = a.wrapping_sub(a ^ {i+1})\n"
  for (name,body) in [("ne_twin30",twins 30 "a = a ^ 1\nb = b ^ 2\n"),
      ("dag_sub_30",String.join sub ++ "a"),("twin40",twins 40),("twin50",twins 50)] do
    IO.FS.withTempDir fun tmp => do
      let dir ← IO.FS.realPath tmp
      let code := s!"namespace example\n@oath @export(\"{name}\")\npub fn {name}(x: u64) -> u64 " ++
        "{\nlet a = x\n" ++ body ++ "\n}\n"
      let (p,plan) ← proposal cmd replay dir name code [64]
      let gate := nativeGate p plan
      require s!"{name}: checked source and interface" (gate && p.interface)
      let key := p.key
      if name.startsWith "twin" then
        let source := (X64.Replay.consumer p X64FallbackExec.digest gate).source
        timed s!"{name} Fallback.build" fun _ => do
          let result := X64.LLVM.Fallback.build source key p.offer
          require s!"{name}: exact LLVM offer" (result.source && result.sent.isNone &&
            decide (result.output = some (.llvm,p.file)))
        return
      let wire := p.links.release.candidate
      let some image := X64.LLVM.Target.read p.file p.entry | throw (IO.userError s!"{name}: ELF")
      let unequal := name == "ne_twin30"
      if unequal then
        timed s!"{name} Calls.validate" fun _ => do
          require "unequal call result" (!X64.LLVM.Calls.validate wire p.file p.entry)
        timed s!"{name} Fallback.fast" fun _ => do
          require "decline optimized offer" (!X64.LLVM.Fallback.fast key p.file none)
      else
        let some m := BIR.Generic.V31.decodeModule wire | throw (IO.userError "subtraction link")
        let some abi := X64.LLVM.select m p.entry | throw (IO.userError "subtraction ABI")
        let some t@(.leaf (.value (.bin .sub 64 _ _))) := X64.LLVM.sourceTree m abi
          | throw (IO.userError "expected symbolic subtraction")
        timed s!"{name} matchesBoth" fun _ => do
          require "both TLS states" (X64.LLVM.matchesBoth image abi t)
      -- Pin the actual LLVM offer, including in the refusal case. A
      -- structural retry would exercise a different publication.
      nativeBundle dir p plan
      timed s!"{name} --native-ground" fun _ => do
        let args := #["--native-ground","native-pin","native-bundle"]
        let out ← IO.Process.output {cmd := replay,cwd := some dir,args}
        require s!"{name}: fresh LLVM verdict" (if unequal then
          out.exitCode == 1 && out.stderr.startsWith "REJECTED (native-ground)"
        else out.exitCode == 0 && out.stdout == s!"CHECKED native-ground {name} llvm fresh\n")

def tests (cmd : Option String) (replay : FilePath) : IO Unit := do
  sharedTerms
  unless (← IO.getEnv "OATH_X64_LLVM") == some "1" do return
  let path := (cmd.or (← IO.getEnv "OATH_BLOOD")).getD "../build/bin/bloath"
  let blood ← IO.FS.realPath path
  sharedNative blood.toString replay.toString
  unless (← IO.getEnv "OATH_WASM_TOOLS") == some "1" do return
  for c in samples do exercise blood.toString replay.toString c
  exercise blood.toString replay.toString ⟨"fold_bits",← IO.FS.readFile "Checks/source/fold_bits.blood",
    64,[0x8200071900021203],0x080e161e0000001e,.structural⟩

end Checks.AcceptanceGates
