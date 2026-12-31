import Checks.X64Loops
import Checks.X64LLVMExec

/- Complete Blood 0.0.28 Library links and LLVM 21 shared objects. The
   ordinary tests consume ELF data only. The optional native comparison
   loads a fresh build after validating the selected exports.

   `cmov` is the same search compiled alone with ThinLTO's
   -x86-cmov-converter=false. `elided` is an untrusted codegen candidate:
   remove the slice bounds branch and its trap block in the emitted IR
   before compiling at -O3. Neither the transformation nor an @oath
   verdict is assumed. The exact v33 edit and reachable preconditions
   are checked by Loops.edited, for both checked and elided machine code. -/
namespace Checks.X64LoopsExec
open Oath.X64 Oath.X64.LLVM
open Oath.BIR.Generic (Code Config)
open Oath.BIR.Generic.V31 (decodeModule)
open X64LLVMExec (host sp)
set_option backward.match.sparseCases false

def directory : System.FilePath := "Checks/x64loops"
def base := 0x700000
def words : List Nat := [2,4,4,9,17,0xffffffff]

structure Case where
  name : String
  args : List Nat
  result : Outcome

def searches : List Case := [
  ⟨"search",[0,0,9],.normal 0⟩,
  ⟨"search",[base,1,3],.normal 1⟩,
  ⟨"search",[base,6,0],.normal 0⟩,
  ⟨"search",[base,6,4],.normal 1⟩,
  ⟨"search",[base,6,11],.normal 4⟩,
  ⟨"search",[base,6,0xffffffff],.normal 5⟩]

def cases : List Case := [
  ⟨"rotate",[0],.normal 0⟩,⟨"rotate",[1],.normal 0⟩,⟨"rotate",[17],.normal 136⟩,
  ⟨"pages",[65536],.trap 4⟩,⟨"pages",[0],.normal 0⟩,⟨"pages",[1],.normal 1⟩,
  ⟨"pages",[12],.normal 22⟩,⟨"pages",[24],.trap 0⟩,
  ⟨"packed",[0,0],.normal 0⟩,⟨"packed",[1,2^63-1],.trap 0⟩,
  ⟨"packed",[3,2^64-3],.normal 0⟩,⟨"packed",[33,2^32],.normal (2^32+33)⟩] ++ searches

def source (p : Code) : Nat → Config → Option Outcome
  | 0,_ => none
  | k+1,q => match q.1 with
    | .run _ => (Loops.advance p q).bind (source p k)
    | .stop _ (.returned (.word v)) => some (.normal v)
    | .stop _ (.trap t ..) => some (.trap t)
    | _ => none

def run (e : LLVM.Target.Image) : Nat → Replay.State → Option Machine
  | 0,_ => none
  | k+1,s => if s.done then some s.cpu else do
    let _ ← Replay.code e.lines s
    run e k (← Loops.follow e host s)

def machine (p : Loops.Certificate) (args xs : List Nat) (deep : Bool) : Option Outcome := do
  let e := p.image
  let m ← X64LLVMExec.install e p.interface.abi args 5
  let size := if deep then (Loops.bottom e).natAbs else 4096
  let stack := m.core.mem.install (sp-size) (Array.replicate size 0xab) true true false
  let mem := stack.install base (xs.flatMap (fun x => Codec.emit x 4)).toArray true false false
  let start := {m with core := {m.core with mem}}
  let out ← run e 4096 {cpu := start}
  guard (SysV.returned start out && out.core.mem.load sp 8 == some 0x500000 &&
    out.core.mem.load (host.tls+0x5c8) 8 == some 0x1234567887654321 &&
    xs.zipIdx.all fun (x,i) => out.core.mem.load (base+4*i) 4 == some x)
  let tls ← host.slots.read out.core.mem
  guard (Replay.get e host out == some tls.code)
  tls.observe (← out.core.regs.read GP.rax p.interface.width)

def compareCase (p : Loops.Certificate) (c : Case) : IO Unit := do
  let g := p.interface
  let ρ := X64LLVMExec.inputs g.abi c.args 0
  let xs := if g.view.isSome then words.take (c.args[1]?.getD 0) else []
  let args := g.args ρ xs
  let ex := g.exported p.source.entry (ascii c.name)
  let entry := ex.start args .frozen
  let expected := source p.source.image.code 4096 entry
  require s!"{c.name} {c.args}: canonical execution"
    (ex.valid .linux args && decide (expected = some c.result))
  require s!"{c.name} {c.args}: machine, TLS, caller frame"
    (decide (machine p c.args xs true = expected))
  if c.name == "pages" && c.args == [65536] then
    require "probes before denied entry" (Loops.pages p.image == 16 &&
      (machine p c.args xs false).isNone)

def loadEdit (bir : List Nat) : Option (Oath.BIR.Generic.Batch.Request × List Nat) := do
  let m ← decodeModule bir
  let [(site,i)] := m.image.code.filter (fun (_,i) =>
    i.action matches .guard (.load ..) .checked) | none
  let .guard check .checked := i.action | none
  return (⟨site,i.frame,check,i.origin,i.fields⟩,i.fields.foldl
    (fun dst field => dst.set field.first check.tags.2) bir)

def checkedSearch (elf : Bytes) : IO Unit := do
  let bir ← faultBytes "x64loops/search"
  let name := ascii "search"
  let some (req,dst) := loadEdit bir | throw (IO.userError "slice load")
  let some index := regenerate elf name | throw (IO.userError "search index")
  require "exact proved load" (Loops.edited bir dst [req] elf name (some index) &&
    !Loops.edited bir dst [] elf name && !Loops.edited bir dst [{req with fields := []}] elf name)
  let some p := Loops.check dst elf name | throw (IO.userError "proved search")
  for c in searches do compareCase p c

def mutation (elf : Bytes) (label fn : String) (pattern : Octets) (pos : Nat)
    (replacement : UInt8) : IO Unit := do
  let name := ascii fn
  let bir ← faultBytes s!"x64loops/{fn}"
  let some e := LLVM.Target.read elf name | throw (IO.userError fn)
  let some l := e.lines.find? fun l => decide ((Oath.X64.encode l.inst).take pattern.length = pattern)
    | throw (IO.userError s!"{label}: instruction not found")
  let some off := e.elf.layout.fileOffset l.pc l.inst.length | throw (IO.userError label)
  let other := elf.setIfInBounds (off+pos) replacement
  let some fresh := regenerate other name | throw (IO.userError s!"{label}: decode")
  require label (pos < l.inst.length && decide (fresh ≠ hint e) &&
    !Loops.validate bir other name (some fresh) && !Loops.validate bir other name &&
    !Loops.validate bir elf name (some fresh))

-- Keep the loop distance, instruction span and branch targets unchanged.
-- Two half-page decrements reach the same RSP but omit the actual store.
def splitProbe (elf : Bytes) : IO Unit := do
  let name := ascii "pages"
  let bir ← faultBytes "x64loops/pages"
  let some e := LLVM.Target.read elf name | throw (IO.userError "probe export")
  let sub : Octets := [0x48,0x81,0xec,0,0x10,0,0]
  let some l := e.lines.find? fun l => decide (Oath.X64.encode l.inst = sub)
    | throw (IO.userError "probe decrement")
  let pair := sub ++ [0x48,0xc7,4,0x24,0,0,0,0]
  let some off := e.elf.layout.fileOffset l.pc pair.length | throw (IO.userError "probe pair")
  let half : Octets := [0x48,0x81,0xec,0,8,0,0]
  let bytes := half ++ half ++ [0x90]
  require "original probe pair" (bytes.length == pair.length &&
    (elf.extract off (off+pair.length)).toList == pair)
  let other := bytes.zipIdx.foldl (fun b (x,i) => b.setIfInBounds (off+i) x) elf
  let some fresh := regenerate other name | throw (IO.userError "split probe decode")
  require "split probe without touch" (decide (fresh ≠ hint e) &&
    !Loops.validate bir other name && !Loops.validate bir other name (some fresh))

def controls (elf : Bytes) : IO Unit := do
  mutation elf "rotated latch" "rotate" [0x75,0xf1] 0 0x74
  mutation elf "wrong addition" "rotate" [0x01,0xd0] 0 0x29
  mutation elf "load stride" "search" [0x45,0x39,0x3c,0xb4] 3 0x74
  mutation elf "zero-trip width" "search" [0x45,0x85,0xf6] 0 0x4d
  mutation elf "slice bound direction" "search" [0x76] 0 0x77
  mutation elf "skip stack page" "pages" [0x48,0x81,0xec,0,0x10] 4 0x20
  mutation elf "missing touch" "pages" [0x48,0xc7,0x04,0x24] 4 1
  splitProbe elf
  mutation elf "caller stack" "pages" [0x89,0x7d,0xcc] 2 0x10
  mutation elf "fill size" "pages" [0xba,0,0,1] 1 1
  mutation elf "store footprint" "pages" [0x88,0x94,0x0d] 3 0xb1
  mutation elf "bit index mask" "packed" [0x41,0x83,0xe0,7] 3 3
  mutation elf "variable shift" "packed" [0x40,0xd2,0xe6] 2 0xee
  mutation elf "RMW address" "packed" [0xc1,0xe9,4] 2 3
  mutation elf "RMW value mask" "packed" [0x80,0xe1,7] 2 3
  mutation elf "CF after BT" "packed" [0x72,0xb2] 0 0x73
  mutation elf "OF after INC" "packed" [0x71,0xad] 0 0x70
  let name := ascii "pages"
  let some e := LLVM.Target.read elf name | throw (IO.userError "sibling")
  let some off := e.elf.layout.fileOffset e.elf.entry.value 1 | throw (IO.userError "sibling offset")
  let other := elf.setIfInBounds off 0x62
  let selected := ascii "rotate"
  let b ← faultBytes "x64loops/rotate"
  require "sibling isolation" ((LLVM.Target.read other name).isNone &&
    Loops.validate b other selected (regenerate other selected) && !Loops.validate b other name)

def corpus (elf : Bytes) : IO Unit := do
  for fn in ["rotate","search","pages","packed"] do
    let bir ← faultBytes s!"x64loops/{fn}"
    let name := ascii fn
    let some index := regenerate elf name | throw (IO.userError s!"decode {fn}")
    let some p := Loops.check bir elf name (some index) | throw (IO.userError s!"loop {fn}")
    for c in cases.filter (·.name == fn) do compareCase p c
  checkedSearch elf
  controls elf
  IO.println s!"Checked LLVM loops: 4 exports, {cases.length} executions, proved load and 17 decoded mutations"

-- Six saved registers precede the large tail in frame3750. In the other
-- two exports LLVM uses push %rax for the eight bytes after the probes.
def frames : List (Nat × Nat × Nat) := [(3750,0,4104),(3800,1,4152),(12000,3,12344)]

def frameCases (size : Nat) : List Case :=
  [⟨s!"frame{size}",[12],.normal 22⟩,⟨s!"frame{size}",[size],.trap 4⟩]

def boundaries (elf : Bytes) : IO Unit := do
  for (size,pages,depth) in frames do
    let fn := s!"frame{size}"
    let name := ascii fn
    let bir ← faultBytes s!"x64loops/frames/{fn}"
    let some index := regenerate elf name | throw (IO.userError s!"decode {fn}")
    let some p := Loops.check bir elf name (some index) | throw (IO.userError s!"refused {fn}")
    let pad := p.image.lines.any fun l => Oath.X64.encode l.inst == [0x50]
    require s!"{fn}: prologue and call slot" (Loops.pages p.image == pages &&
      pad == (pages != 0) && decide (Loops.bottom p.image ≤ -Int.ofNat depth - 8) &&
      [p.clean,p.stale].all fun d => decide (d.body.file.sp = -Int.ofNat depth ∧
        d.body.probed = if pages = 0 then -48 else -Int.ofNat depth))
    for c in frameCases size do compareCase p c
  IO.println "Checked stack boundaries: 3750, 3800 and 12000 bytes, normal and denied entries"

def pinned (stem digest : String) : IO Bytes := do
  let proc ← IO.Process.spawn {
    cmd := "gzip",args := #["-dc",(directory / s!"{stem}-elf.gz").toString],stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  require s!"pinned {stem} ELF" ((← proc.wait) == 0 && Oath.BIR.Pin.hex (Oath.sha256 data) == digest)
  return data.data

def build (dir src : System.FilePath) (stem : String) : IO String := do
  let path := (dir / s!"{stem}.so").toString
  let pkg := dir / stem
  IO.FS.createDir pkg
  for file in ["package.blood",s!"{stem}.blood"] do
    IO.FS.writeFile (pkg / file) (← IO.FS.readFile (src / file))
  discard <| IO.Process.run {
    cmd := "blood",cwd := some pkg,env := #[("BLOOD_DB",some (dir / s!"{stem}-db").toString)],
    args := #["build",".","--emit","cdylib","--release","--opt","3",
      "--target","x86_64-unknown-linux-gnu","-o",path]}
  return path

def dlopen (app path : String) (cases : List Case) : IO Unit := do
  let params := cases.flatMap fun c => c.name :: ((c.args ++ [0,0,0]).take 3).map toString
  let stdout ← IO.Process.run {cmd := app,args := (path :: params).toArray}
  let rows := stdout.trimAscii.toString.splitOn "\n"
  require "native observation count" (rows.length == cases.length)
  for (c,line) in cases.zip rows do
    let some [word,code] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "native probe output")
    let width := if c.name == "pages" || c.name.startsWith "frame" then 8
                 else if c.name == "packed" then 64 else 32
    let obs := TLS.observe ⟨0,false,code⟩ (word%2^width)
    require s!"native {c.name} {c.args}" (decide (obs = some c.result))
  IO.println s!"Compared {cases.length} loop dlopen calls, TLS codes, borrowed words and SysV frames"

def native (dir : System.FilePath) : IO Unit := do
  let app := (dir / "probe").toString
  discard <| IO.Process.run {cmd := "cc",args := #["-O2","-Wall","-Wextra","-Werror",
    (directory / "native.c").toString,(directory / "probe.S").toString,"-ldl","-o",app]}
  let path ← build dir directory "loops"
  corpus (← IO.FS.readBinFile path).data
  dlopen app path cases
  let obj ← build dir (directory / "frames") "frames"
  boundaries (← IO.FS.readBinFile obj).data
  dlopen app obj (frames.flatMap fun f => frameCases f.1)

def tests : IO Unit := do
  corpus (← pinned "release" "00acd106b37f1afbe68a20aa4f2a090d6c83e91406a56527bd9e1459fc50aaa5")
  boundaries (← pinned "frames/release" "34a89c5bb5065868a3f0d6e39e3df38889270605eb3c5f6c7f1e5f699d2b895b")
  let moves ← pinned "cmov" "d1c47ebd420dc9027776a408868b4dd72ddee8bf9abb72b4ab575fa55b976e50"
  checkedSearch moves
  mutation moves "interval update" "search" [0x0f,0x42,0xc1] 1 0x43
  checkedSearch (← pinned "elided" "fd3794bcab26c128978362bc1a7262d8fb293f8ac63b3fce41e0e34a06453a13")
  IO.println "Checked CMOV and bounds-elided searches, including a changed interval update"
  if (← IO.getEnv "OATH_X64_LLVM") == some "1" then
    IO.FS.withTempDir fun dir => do native (← IO.FS.realPath dir)

end Checks.X64LoopsExec
