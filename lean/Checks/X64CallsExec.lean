import Checks.X64Calls
import Checks.X64LoopsExec

/- Complete v33 Library links and an ELF built by Blood 0.0.28, LLVM 21.
   The offline suite treats the saved object as data. OATH_X64_LLVM=1
   validates a fresh --release --opt 3 build before loading it. -/
namespace Checks.X64CallsExec
open Oath.X64 Oath.X64.LLVM
open Oath.BIR.Generic (FP)
open X64LLVMExec (Case host inputs sn quiet sp)
set_option backward.match.sparseCases false

def directory : System.FilePath := "Checks/x64calls"
def dn := 0x7ff0000000000042
def one := 0x3f800000
def two := 0x40000000
def oneD := 0x3ff0000000000000
def twoD := 0x4000000000000000

-- Canonical BIR and usual machine results. Only arithmetic NaNs can
-- vary in native execution. In particular dn is signaling, even at RET.
def cases : List Case := [
  ⟨"helper",[9,25],.normal 11⟩,
  ⟨"fraction",[twoD,0x4018000000000000],.normal 0x4014000000000000⟩,
  ⟨"fraction",[oneD,dn],.normal FP.f64.nan⟩,
  ⟨"nested",[96],.normal 99⟩,⟨"nested",[97],.trap 4⟩,⟨"nested",[3],.normal 0⟩,
  ⟨"recursive",[19,0],.normal 19⟩,⟨"recursive",[91,23],.normal 2⟩,
  ⟨"recursive",[42,0xffffffff],.normal 505290270⟩,
  ⟨"int32",[0x4effffff],.normal 0x7fffff80⟩,⟨"int32",[0x4f000000],.normal 0x7fffffff⟩,
  ⟨"int32",[0xff800000],.normal 0x80000000⟩,⟨"int32",[sn],.normal 0⟩,
  ⟨"int32",[0xc0200000],.normal 0xfffffffe⟩,
  ⟨"int64",[0x43dfffffffffffff],.normal 0x7ffffffffffffc00⟩,
  ⟨"int64",[0x43e0000000000000],.normal (2^63-1)⟩,
  ⟨"int64",[0xfff0000000000000],.normal (2^63)⟩,⟨"int64",[dn],.normal 0⟩,
  ⟨"int64",[0xc004000000000000],.normal (2^64-2)⟩,
  ⟨"root32",[0x40800000],.normal two⟩,⟨"root32",[0xbf800000],.normal FP.f32.nan⟩,
  ⟨"root64",[0x4010000000000000],.normal twoD⟩,⟨"root64",[2^63],.normal (2^63)⟩,
  ⟨"down32",[0xbfc00000],.normal 0xc0000000⟩,
  ⟨"down64",[0x3ff8000000000000],.normal oneD⟩,
  ⟨"less32",[two,one],.normal 1⟩,⟨"less32",[sn,one],.normal 0⟩,
  ⟨"less64",[twoD,oneD],.normal 1⟩,⟨"less64",[0,2^63],.normal 0⟩,
  ⟨"larger",[oneD,dn],.normal dn⟩,⟨"larger",[dn,oneD],.normal oneD⟩,
  ⟨"larger",[0,2^63],.normal (2^63)⟩,⟨"smaller",[twoD,dn],.normal dn⟩,
  ⟨"smaller",[2^63,0],.normal 0⟩,⟨"smaller",[oneD,twoD],.normal oneD⟩,
  ⟨"plus_bits",[sn,one],.normal FP.f32.nan⟩,⟨"plus_bits",[one,0x33800000],.normal one⟩,
  ⟨"v2",[1,1],.normal 2⟩,⟨"v2",[2^31,2^31],.normal (2^31)⟩,
  ⟨"v4",[one,two,0xc0400000,0x40800000,two],.normal 0x41300000⟩,
  -- ((2^30 + 1) - 2^30) + 1 rounds to one; pairwise summation gives zero.
  ⟨"v4",[0x4e800000,one,0xce800000,one,one],.normal one⟩,
  ⟨"v4",[sn,sn,sn,sn,two],.normal FP.f32.nan⟩,
  ⟨"v8",[two,one],.normal 0x41000000⟩,⟨"v8",[sn,one],.normal 0x41000000⟩,
  ⟨"v8",[one,sn],.normal FP.f32.nan⟩,
  ⟨"d2",[twoD,oneD],.normal twoD⟩,⟨"d4",[oneD,twoD],.normal 0x4020000000000000⟩,
  ⟨"dproduct",[0x4008000000000000,twoD],.normal 0x4038000000000000⟩]

def install (c : Calls.Certificate) (xs : List Nat) (stale : Nat) : Option Machine := do
  let m ← X64LLVMExec.install c.image c.abi xs stale
  let mem := c.image.elf.constants.foldl (fun (t : ByteMap) s =>
    t.install s.source.addr s.bytes true false false) m.core.mem
  return {m with core := {m.core with mem}}

def blamed (p : Oath.BIR.Generic.Code) (caller : Nat) : Nat → Oath.BIR.Generic.Config → Bool
  | 0,_ => false
  | k+1,q => match q.1 with
    | .run _ => (Loops.advance p q).any (blamed p caller k)
    | .stop s (.trap 4 o (some owner)) =>
      s.saved.head?.any fun c =>
        owner == caller && c.id == caller && s.id != caller &&
        decide (o = (Oath.BIR.Generic.fetch p ⟨c.id,c.frame.block,c.frame.pc⟩).bind (·.origin))
    | _ => false

def compareCase (dir : String) (elf : Bytes) (test : Case) : IO ABI := do
  let bir ← faultBytes s!"{dir}/{test.name}"
  let name := ascii test.name
  let tag := s!"{test.name} {test.args}"
  let some sidecar := Calls.regenerate elf name | throw (IO.userError s!"decode {tag}")
  let some c := Calls.check bir elf name | throw (IO.userError s!"refused {tag}")
  let ρ := inputs c.abi test.args quiet
  let p := c.source.image.code
  let canonical := X64LoopsExec.source p 4096 (c.start name ρ .frozen)
  require s!"{tag}: canonical BIR" (decide (canonical = some test.out))
  if test.name == "nested" && test.args == [97] then
    for mode in [Oath.BIR.Mode.contract,.frozen] do
      require "nested requirement belongs to the caller" (blamed p c.source.entry 4096 (c.start name ρ mode))
  let some m := install c test.args 5 | throw (IO.userError s!"install {tag}")
  let some r := Calls.invoke bir elf name host ρ m (some sidecar)
    | throw (IO.userError s!"machine replay {tag}")
  require s!"{tag}: result, TLS, stack and saved depth" (decide (some r.answer = canonical) &&
    r.cpu.core.mem.load sp 8 == some 0x500000 &&
    r.cpu.core.mem.load (host.tls+0x5c8) 8 == some 0x1234567887654321)
  if test.name == "plus_bits" && test.args.head? == some sn then
    let alt := Calls.replay c host ρ m (fun _ => some quiet)
    require "quiet arithmetic reply survives bitcast" (alt.any (fun z => decide (z.answer = .normal quiet)) &&
      (Calls.replay c host ρ m (fun _ => some sn)).isNone)
    for csr in [0x1fc0,0x3f80,0x9f80] do
      require "altered MXCSR controls" (Calls.replay c host ρ {m with mxcsr := csr}).isNone
  if test.name == "v4" && test.args.head? == some sn then
    let bits := quiet + (quiet+1)*2^32 + (quiet+2)*2^64 + (quiet+3)*2^96
    let alt := Calls.replay c host ρ m (fun i => some (if i = 0 then bits else quiet+i))
    require "independent lane and reduction choices"
      (alt.any (fun z => decide (z.answer = .normal (quiet+3))) &&
       (Calls.replay c host ρ m (fun i => if i = 0 then some (bits%2^96 + sn*2^96) else none)).isNone)
  return c.abi

def corpus (elf : Bytes) : IO (List ABI) := do
  let abis ← cases.mapM (compareCase "x64calls" elf)
  let name := ascii "scale_probe"
  let bir ← faultBytes "x64calls/scale_probe"
  let some e := Calls.image elf (ascii "v4") | throw (IO.userError "symbols")
  let some sym := selectExport e.elf.symbols name | throw (IO.userError "scale_probe")
  let some body := e.atVA sym.value sym.size | throw (IO.userError "scale_probe body")
  let contains := fun (pattern : Octets) =>
    (List.range body.size).any fun i => (body.slice i pattern.length).any (·.toList == pattern)
  require "refuse grouped turns and scalar tail" (contains [0xc5,0xfc,0x59,0x8d] &&
    contains [0xc5,0xd2,0x59,0x84] && !Calls.validate bir elf name (Calls.regenerate elf name))
  IO.println s!"Checked LLVM calls, recursion, scalar FP and register SIMD: {cases.length} BIR and machine replays"
  return abis

def pinned (dir : System.FilePath) (digest : String) : IO Bytes := do
  let proc ← IO.Process.spawn {
    cmd := "gzip",args := #["-dc",(dir / "release-elf.gz").toString],stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  require s!"pinned {dir} ELF" ((← proc.wait) == 0 && Oath.BIR.Pin.hex (Oath.sha256 data) == digest)
  return data.data

def exactBits : IO Unit := do
  let elf ← pinned X64LLVMExec.directory "8555ce7e5ee34ebb2c236a13c603b280ed1aa812c534bfd9a9d3268e02b2e049"
  for c in X64LLVMExec.cases do
    if ["exact","magnitude","select_bits","multiply"].contains c.name then
      let out := if c.name == "multiply" && c.args.head? == some sn then Outcome.normal FP.f32.nan else c.out
      discard <| compareCase "x64llvm" elf {c with out}
  let bir ← faultBytes "x64llvm/neutral"
  let name := ascii "neutral"
  let some index := Calls.regenerate elf name | throw (IO.userError "neutral decode")
  require "refuse signaling-NaN identity elisions" (!Calls.validate bir elf name (some index) &&
    !Calls.validate bir elf name)

-- Link-time virtual addresses in the pinned ELF, including local helpers
-- outside the selected export. Check the original bytes at every edit.
-- A changed read-only constant leaves the executable index unchanged.
def mutation (elf : Bytes) (label fn : String) (pc : Nat) (old new : Octets)
    (code := true) : IO Unit := do
  let name := ascii fn
  let bir ← faultBytes s!"x64calls/{fn}"
  let some e := Calls.image elf name | throw (IO.userError fn)
  let some off := e.elf.layout.fileOffset pc old.length | throw (IO.userError label)
  require s!"original {label}" (old.length == new.length && old != new &&
    (elf.extract off (off+old.length)).toList == old)
  let edited := new.zipIdx.foldl (fun b (x,i) => b.setIfInBounds (off+i) x) elf
  let some fresh := Calls.regenerate edited name | throw (IO.userError s!"{label}: decode")
  require label (decide (fresh ≠ Calls.hint e) == code &&
    !Calls.validate bir edited name && !Calls.validate bir edited name (some fresh) &&
    (!code || !Calls.validate bir elf name (some fresh)))

def controls (elf : Bytes) : IO Unit := do
  mutation elf "redirect helper to divide" "helper" 0x7882 [0x7a] [0x8a]
  mutation elf "wrong integer argument" "helper" 0x7880 [0xf6] [0xf7]
  mutation elf "wrong integer return" "helper" 0x7898 [0xc8] [0xca]
  mutation elf "misaligned CALL" "helper" 0x77f0 [0x28] [0x20]
  mutation elf "wrong XMM argument" "fraction" 0x7775 [0x4d] [0x55]
  mutation elf "wrong XMM return" "fraction" 0x7413 [0xc1] [0xc9]
  mutation elf "nested requirement" "nested" 0x7472 [0x60] [0x61]
  mutation elf "recursive destination" "recursive" 0x7453 [0xe9] [0xa9]
  mutation elf "recursive RBX restore" "recursive" 0x745f [0x5b] [0x59]
  mutation elf "recursive base case" "recursive" 0x7467 [0xf8] [0xf0]
  mutation elf "upper clamp" "int32" 0x7929 [0x46] [0x47]
  mutation elf "NaN clamp" "int64" 0x79aa [0x4b] [0x4a]
  mutation elf "cutoff constant" "int32" 0x1800 [0xff] [0xfe] false
  mutation elf "floor changed to ceiling" "down64" 0x761c [9] [10]
  mutation elf "comparison result" "less32" 0x7a74 [0x97] [0x96]
  mutation elf "scalar SRC2" "larger" 0x7a10 [0xf0] [0xf8]
  mutation elf "lane insertion" "v4" 0x82b1 [0x10] [0x20]
  mutation elf "packed operation" "dproduct" 0x7689 [0x59] [0x58]
  mutation elf "reduction operand" "v4" 0x82de [0xc9] [0xca]
  mutation elf "swapped vmaxps" "v4" 0x82cb [0xf0,0x5f,0xc0] [0xf8,0x5f,0xc1]
  mutation elf "swapped vminps" "v8" 0x8344 [0xfc,0x5d,0xc1] [0xf4,0x5d,0xc0]
  -- Move the last shuffle before the third addition's inputs are
  -- consumed, then add lanes 2 and 3 first. The last ADD stays intact.
  mutation elf "pairwise reduction" "v4" 0x82db
    [0xc5,0xea,0x58,0xc9,0xc5,0xf8,0xc6,0xc0,0xff]
    [0xc5,0xf8,0xc6,0xc0,0xff,0xc5,0xea,0x58,0xc0]
  IO.println "Refused 19 one-byte edits, two swapped extrema and a pairwise sum with regenerated sidecars"

def params (a : ABI) (c : Case) : List String :=
  let xs := a.inputs.zip c.args
  let gp := xs.filterMap fun (p,x) => match p.channel with | .integer _ => some x | _ => none
  let vec := xs.filterMap fun (p,x) => match p.channel with | .vector .. => some x | _ => none
  c.name :: toString a.vector.toNat ::
    (((gp ++ [11,12,13]).take 3 ++ (vec ++ [21,22,23,24,25]).take 5).map toString)

def native (dir : System.FilePath) : IO Unit := do
  let path ← X64LoopsExec.build dir directory "numbers"
  let abis ← corpus (← IO.FS.readBinFile path).data
  let app := (dir / "probe").toString
  discard <| IO.Process.run {cmd := "cc",args := #["-O2","-Wall","-Wextra","-Werror",
    (directory / "native.c").toString,(directory / "probe.S").toString,"-ldl","-o",app]}
  let calls := abis.zip cases
  let stdout ← IO.Process.run {cmd := app,args := (path :: calls.flatMap (fun (a,c) => params a c)).toArray}
  let rows := stdout.trimAscii.toString.splitOn "\n"
  require "native observation count" (rows.length == cases.length)
  for ((a,c),line) in calls.zip rows do
    let some [word,code] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "native probe output")
    let obs := TLS.observe ⟨0,false,code⟩ (word%2^a.width)
    let f := if a.width == 64 then FP.f64 else FP.f32
    let ok := match c.out,obs with
      | .normal x,some (.normal y) => Structural.Numeric.allowed f x y
      | _,_ => decide (obs = some c.out)
    require s!"native {c.name} {c.args}, word={word}, code={code}" ok
  IO.println s!"Compared {cases.length} fresh Blood -O3 dlopen calls, TLS codes, MXCSR and SysV frames"

def tests : IO Unit := do
  let elf ← pinned directory "c49aba6edbb8adc416c134869ea23d7583732804ad243fcf8d8ad315049b11e3"
  discard <| corpus elf
  exactBits
  controls elf
  if (← IO.getEnv "OATH_X64_LLVM") == some "1" then
    IO.FS.withTempDir fun dir => do native (← IO.FS.realPath dir)

end Checks.X64CallsExec
