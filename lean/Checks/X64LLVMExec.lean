import Checks.X64LLVM
import Checks.Support
import Checks.Translator
import Oath.BIR.Pin

/- Blood 0.0.28, LLVM 21, Linux x86-64. The v33 fixtures are the complete
   Library links hashed by `goals FILE example.NAME --safety --json`.
   release-elf.gz is the complete shared object from the build below.
   The ordinary suite reads it as data only. OATH_X64_LLVM=1 repeats the
   suite on a fresh build and loads only that build in the native probe. -/
namespace Checks.X64LLVMExec
open Oath.X64 Oath.X64.LLVM
open Oath.BIR.Generic (FP)
set_option backward.match.sparseCases false

def directory : System.FilePath := "Checks/x64llvm"
def sn := 0x7f800042
def quiet := 0xffc00042

structure Case where
  name : String
  args : List Nat
  out : Outcome

-- A zero result after overflow, and another after a denied entry, exercise
-- reset on the same thread. Arithmetic NaN signs and payloads may vary.
def cases : List Case := [
  ⟨"twice",[0xffffffff],.trap 0⟩,⟨"twice",[0],.normal 0⟩,⟨"twice",[21],.normal 42⟩,
  ⟨"signed_add",[0x7fffffff,1],.trap 0⟩,⟨"signed_add",[0xffffffff,1],.normal 0⟩,
  ⟨"signed_product",[0x80000000,0xffffffff],.trap 0⟩,
  ⟨"signed_product",[0xfffffffe,3],.normal 0xfffffffa⟩,
  ⟨"product",[0x80000000],.trap 0⟩,⟨"product",[7],.normal 91⟩,
  ⟨"guarded",[97],.trap 4⟩,⟨"guarded",[0],.normal 0⟩,⟨"guarded",[96],.normal 96⟩,
  ⟨"lesser",[1,0xffffffff],.normal 1⟩,⟨"lesser",[12,9],.normal 9⟩,
  ⟨"bits",[0x808,0x100],.normal 1⟩,⟨"scaled",[0xb6],.normal 55⟩,
  ⟨"shifted",[0x7f],.normal 24⟩,⟨"folded",[0x80000000],.normal 42⟩,
  ⟨"exact",[sn],.normal 0xff800042⟩,⟨"magnitude",[0xff800042],.normal sn⟩,
  ⟨"select_bits",[sn,quiet,0],.normal sn⟩,⟨"select_bits",[sn,quiet,1],.normal quiet⟩,
  ⟨"multiply",[0x3fc00000,0x40000000],.normal 0x40400000⟩,
  ⟨"multiply",[sn,0x40000000],.normal quiet⟩]

def inputs (a : ABI) (xs : List Nat) (payload : Nat) : Inputs :=
  let kv := (a.inputs.map (·.slot)).zip xs
  ⟨fun i => (kv.lookup i).getD 0,fun _ => payload⟩

def host : Replay.Host := ⟨0x200000,0x300000,fun n =>
  ⟨fun i => (0x12340000+n*16+i.val).toUInt64,fun _ => .zero⟩,fun n => (n+1,116)⟩

def sp := 0x400008

def install (e : LLVM.Target.Image) (a : ABI) (xs : List Nat) (stale : Nat)
    (active := false) : Option Machine := do
  let mem := e.elf.executable.foldl (fun (m : ByteMap) s =>
    m.install s.source.addr s.bytes true false true) .empty
  let mem := e.elf.relocations.foldl (fun (m : ByteMap) r =>
    if e.service r.site "_setjmp" then
      m.install r.site (Codec.emit host.setjmp 8).toArray true false false else m) mem
  let mem := mem.install (sp-4096) (Array.replicate 4096 0) true true false
  let mem := mem.install sp (Codec.emit 0x500000 8).toArray true false false
  let mem := mem.install host.tls (Array.replicate 0x5d8 0) true true false
  let mem ← host.slots.write mem ⟨0x600000,active,stale⟩
  let mem ← mem.store (host.tls+0x30) 1 (if stale = 0 then 0 else 97)
  let mem ← mem.store (host.tls+0x5c8) 8 0x1234567887654321
  let regs : Regs := ⟨fun i => some ((2^63+i.val).toUInt64)⟩
  let start : Machine := {core := {pc := e.elf.entry.value,mem,regs := regs.write GP.rsp 64 sp}}
  return (a.inputs.zip xs).foldl (fun (m : Machine) (p,x) => match p.channel with
    | .integer r => {m with core := m.core.put r x}
    | .vector _ r => m.put r true 128 x
    | .stack _ => m) start

def checkCase (elf : Bytes) (c : Case) : IO Unit := do
  let bir ← faultBytes s!"x64llvm/{c.name}"
  let name := ascii c.name
  let some proof := check bir elf name | throw (IO.userError s!"refused release {c.name}")
  let ρ := inputs proof.abi c.args quiet
  let some start := install proof.image proof.abi c.args 5 | throw (IO.userError "installation")
  let some out := Replay.invoke bir elf name host ρ start (regenerate elf name)
    | throw (IO.userError s!"machine replay {c.name} {c.args}")
  require s!"{c.name} return, trap code and saved runtime state"
    (decide (out.answer = c.out ∧
      out.cpu.core.mem.load (host.tls+0x5c8) 8 = some 0x1234567887654321))
  if c.name == "guarded" then
    let some busy := install proof.image proof.abi c.args 5 true | throw (IO.userError "busy TLS")
    require "active unwind" (Replay.replay proof host ρ busy).isNone

def mutation (elf : Bytes) (label fn : String) (pattern : Octets) (pos : Nat)
    (replacement : UInt8) : IO Unit := do
  let name := ascii fn
  let bir ← faultBytes s!"x64llvm/{fn}"
  let some e := LLVM.Target.read elf name | throw (IO.userError fn)
  let some l := e.lines.find? fun l => decide ((Oath.X64.encode l.inst).take pattern.length = pattern)
    | throw (IO.userError s!"{label}: instruction not found")
  let some off := e.elf.layout.fileOffset l.pc l.inst.length | throw (IO.userError label)
  let edited := elf.setIfInBounds (off+pos) replacement
  let some fresh := regenerate edited name | throw (IO.userError s!"{label}: mutation did not decode")
  require label (pos < l.inst.length && decide (fresh ≠ hint e) &&
    !validate bir edited name (some fresh) && !validate bir edited name &&
    !validate bir elf name (some fresh))

def controls (elf : Bytes) : IO Unit := do
  mutation elf "add becomes sub" "twice" [0x01,0xc9] 0 0x29
  mutation elf "wrong successor" "twice" [0x72] 1 0
  mutation elf "carry instead of overflow" "signed_add" [0x70] 0 0x72
  mutation elf "inverted conditional move" "lesser" [0x41,0x0f,0x42] 2 0x43
  mutation elf "only AL written" "twice" [0x89,0xc8] 0 0x88
  mutation elf "missing reset" "folded" [0xc7,0x01] 2 1
  mutation elf "nonzero sentinel" "twice" [0x31,0xc0] 1 0xc9
  mutation elf "callee-saved clobber" "twice" [0x5b] 0 0x59
  mutation elf "wrong floating opcode" "multiply" [0xc5,0xfa,0x59] 2 0x58
  let bir ← faultBytes "x64llvm/signed_add"
  -- The signed i32 entry changes to u32; ABI width, name and ELF are unchanged.
  let unsigned := bir.set 117 2
  let name := ascii "signed_add"
  let some m := Oath.BIR.Generic.V31.decodeModule unsigned | throw (IO.userError "unsigned link")
  let some a := select m name | throw (IO.userError "unsigned selection")
  require "erased signedness" ((sourceTree m a).isSome &&
    !validate unsigned elf name (regenerate elf name))
  let some e := LLVM.Target.read elf name | throw (IO.userError "sibling")
  let some pos := e.elf.layout.fileOffset e.elf.entry.value 1 | throw (IO.userError "sibling offset")
  let other := elf.setIfInBounds pos 0x62
  let chosen := ascii "twice"
  let b ← faultBytes "x64llvm/twice"
  require "unsupported sibling left opaque" ((LLVM.Target.read other name).isNone &&
    validate b other chosen (regenerate other chosen) && !validate bir elf chosen)
  let some g := selectExport e.elf.symbols (ascii "blood_last_trap_code")
    | throw (IO.userError "getter")
  let some offset := e.elf.layout.fileOffset g.value g.size | throw (IO.userError "getter offset")
  require "wrong TLS getter" (!validate b (elf.setIfInBounds (offset+18) 0x34) chosen)

def neutral (elf : Bytes) : IO Unit := do
  let bir ← faultBytes "x64llvm/neutral"
  let name := ascii "neutral"
  let some m := Oath.BIR.Generic.V31.decodeModule bir | throw (IO.userError "neutral link")
  let some a := select m name | throw (IO.userError "neutral selection")
  let some t := sourceTree m a | throw (IO.userError "neutral BIR")
  let some e := LLVM.Target.read elf name | throw (IO.userError "neutral ELF")
  for stale in [false,true] do
    let some u := LLVM.Target.tree e a stale | throw (IO.userError "neutral target")
    for k in [:4] do
      let ρ := inputs a [sn,k] quiet
      require s!"identity {k}, stale={stale}" (decide (t.eval ρ = .normal quiet ∧
        u.eval ρ = .normal sn))
  require "signaling NaN with fresh hint" (!validate bir elf name (some (hint e)) &&
    !validate bir elf name)

def corpus (elf : Bytes) : IO Unit := do
  for c in cases do checkCase elf c
  controls elf
  neutral elf
  IO.println s!"Checked LLVM scalar ELF: 14 exports, {cases.length} machine replays, 9 decoded mutations and 4 refused identities"

def native (dir : System.FilePath) : IO Unit := do
  let path := (dir / "scalar.so").toString
  let app := (dir / "probe").toString
  let pkg := dir / "pkg"
  IO.FS.createDir pkg
  for file in ["package.blood","scalar.blood","neutral.blood"] do
    IO.FS.writeFile (pkg / file) (← IO.FS.readFile (directory / file))
  discard <| IO.Process.run {
    cmd := "blood",cwd := some pkg,env := #[("BLOOD_DB",some (dir / "db").toString)],
    args := #["build",".","--emit","cdylib","--release","--opt","3",
      "--target","x86_64-unknown-linux-gnu","-o",path]}
  let elf := (← IO.FS.readBinFile path).data
  corpus elf
  discard <| IO.Process.run {cmd := "cc",args := #["-O2","-Wall","-Wextra","-Werror",
    (directory / "native.c").toString,(directory / "probe.S").toString,"-ldl","-o",app]}
  let calls := cases ++ (List.range 4).map fun i => Case.mk "neutral" [sn,i] (.normal sn)
  let params := calls.flatMap fun c => c.name :: (((c.args ++ [0,0,0]).take 3).map toString ++
    [if c.name == "multiply" then "1" else "0"])
  let stdout ← IO.Process.run {cmd := app,args := (path :: params).toArray}
  let rows := stdout.trimAscii.toString.splitOn "\n"
  require "native observation count" (rows.length == calls.length)
  for (c,line) in calls.zip rows do
    let some [word,code] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "native probe output")
    let obs := TLS.observe ⟨0,false,code⟩ word
    if c.name == "multiply" && c.args.head? == some sn then
      require "native quiet production" (code == 0 && Structural.Numeric.allowed .f32 FP.f32.nan word)
    else require s!"native {c.name} {c.args}" (decide (obs = some c.out))
  IO.println s!"Compared {calls.length} dlopen calls, TLS codes and SysV frames on fresh Blood -O3 output"

def tests : IO Unit := do
  require "refuse dirty AL transported by push/pop" X64LLVM.dirtyBool
  let proc ← IO.Process.spawn {
    cmd := "gzip",args := #["-dc",(directory / "release-elf.gz").toString],
    stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  require "pinned release ELF" ((← proc.wait) == 0 && Oath.BIR.Pin.hex (Oath.sha256 data) ==
    "8555ce7e5ee34ebb2c236a13c603b280ed1aa812c534bfd9a9d3268e02b2e049")
  corpus data.data
  if (← IO.getEnv "OATH_X64_LLVM") == some "1" then
    IO.FS.withTempDir fun dir => do native (← IO.FS.realPath dir)

end Checks.X64LLVMExec
