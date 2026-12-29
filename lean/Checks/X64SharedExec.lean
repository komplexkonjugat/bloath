import Checks.X64Shared
import Checks.X64Heap
import Checks.X64Numeric
import Checks.X64StorageExec

/- Load the RX and R pages from the file, supply the relocated GOT and
   thread state, and call both exports. Each case starts with a stale
   code of five. x64prime-bir.hex is the Blood 0.0.26 v32 link of
   release-examples/prime_count_reference.blood (limit 10,000,000). -/
namespace Checks.X64SharedExec
open Oath.X64 Oath.X64.Structural Oath.X64.Structural.DSO
open Oath.BIR.Opt.Release (Arg)
open Oath.BIR.Generic
open Checks.X64Shared
set_option backward.match.sparseCases false

def sn := 0x7f800042
def payload := 0x7fc00042

def fixtures : List (String × X64StorageExec.Calls) := [
  ("double",[([.word (2^62)],.trap 0),([.word 0],.normal 0),([.word 17],.normal 34)]),
  ("midpoint_u32",[([.word 9,.word 8],.trap 4),([.word 7,.word 100],.normal 53)]),
  ("nested",[([.word 101],.trap 4),([.word 41],.normal 41)]),
  ("recede_move",[([.word 0],.trap 4),([.word 4],.normal 1)]),
  ("owned/pages",[([.word 4096],.normal 42),([.word 4097],.trap 3)]),
  ("owned/cells",[([.word 0],.trap 1),([.word 1],.normal 0),([.word 2],.trap 3),
    ([.word 3],.normal 1)]),
  ("aggregates/fields",[([.word 42],.normal 59)]),
  ("views/read",[([.view 0 []],.trap 3),([.view 0x30000 [2,3,4]],.normal 1)]),
  ("views/mixed",[(X64StorageExec.mixed 0,.normal 17),(X64StorageExec.mixed 1,.normal 8),
    (X64StorageExec.mixed 2,.normal 2)]),
  ("heap/text",[([.word 0],.normal 5),([.word 1],.normal 109),([.word 4],.normal 114),
    ([.word 5],.normal 0)]),
  ("heap/work",[([.word 0],.normal 0),([.word 1],.normal 1),([.word 2],.normal 9),
    ([.word 3],.normal 9),([.word 4],.normal 9)]),
  ("numeric/scale_probe",[([.word 0x3f800000,.word 0x40000000],.normal 0x41800000),
    ([.word sn,.word 0x40000000],.normal payload)]),
  ("numeric/neutral",(List.range 4).map fun i => ([.word sn,.word i],.normal payload)),
  ("numeric/roots",[([.word 0x4010000000000000,.word 0],.normal 0x4000000000000000)]),
  ("x64prime",[([.word 0],.normal 0),([.word 10000001],.trap 4),([.word 1],.normal 0),
    ([.word 5],.normal 3),([.word (2^32-1)],.trap 4)])]

def load (elf : Bytes) (p : DSO.Plan) (args : List Arg) : DSO.Call :=
  let t := DSO.object [] []
  let m := match p with
    | .numeric q => (X64Numeric.host q t (args.flatMap Storage.raw)).start
    | _ => (X64Storage.host t.toText args).start
  let mem := (install m.core.mem).install 0x2000 (elf.extract 0x1000 0x5000) true false true
  let mem := mem.install poolPC (elf.extract 0x5000 0x6000) true false false
  let caller := {m with core := {m.core.put GP.r10 0 with pc := entryPC,mem}}
  let tape := if p matches .numeric _ then List.replicate 600 (Numeric.prefer (some payload)) else []
  ⟨thread,caller,args,0x80000,X64Heap.policy,2200,4096,tape⟩

def returned (p : DSO.Plan) (r : Result) (answer : Outcome) :=
  let want := codeOf answer
  let s := {r.out with core := {r.out.core.put GP.rsp sp with pc := lastPC}}
  decide (r.answer = answer ∧ r.out.core.regs.read GP.rdx = some want ∧
    thread.slots.read r.out.core.mem = some ⟨123,false,want⟩) &&
    (p.floating.all fun f => decide (SysV.Result.xmm0.read r.out f.width = r.out.core.regs.read GP.rax)) &&
    (getter thread s).any (fun out => decide (out.core.regs.read GP.rax = some want))

def mutation (m : V31.Module) (elf : Bytes) (t : Numeric.Binary) (fixture : String) : Bool :=
  let reject := fun (bs : Bytes) => decide (bs ≠ elf) && !validate m bs
  let find := fun pred => (t.pieces.find? pred).map fun l => l.boundary.addr-0x1000
  match fixture with
  | "double" =>
    reject (elf.setIfInBounds 16 2) && reject (elf.setIfInBounds 180 7) &&
    reject (elf.setIfInBounds 0x268 0xe1) && reject (elf.setIfInBounds 0x2000 0x90) &&
    reject (elf.setIfInBounds 0x1ff0 0x75) && reject (elf.setIfInBounds 0x10ab 0x90) &&
    reject (elf.setIfInBounds 0x3b0 0) && !validate {m with target := []} elf
  | "x64prime" =>
    (find fun l => decide (l.bytes.take 2 = [0x0f,0x85])).any fun j =>
      let other := elf.setIfInBounds (j+1) 0x84
      (decodeElf other name).isSome && reject other
  | "numeric/neutral" =>
    (find fun l => decide (l.bytes = [0xc5,0xfa,0x59,0xc1])).any fun j =>
      let other := (List.range 4).foldl (fun bs k => bs.setIfInBounds (j+k) 0x90) elf
      (decodeElf other name).isSome && reject other
  | "heap/text" => reject (elf.setIfInBounds 0x5000 0)
  | "nested" =>
    -- Select a callee. The two other frames cannot contribute code or
    -- labels, even if a sibling's entry is unsupported when selected.
    let only := {m with entry := 2}
    let frames := m.frames.map fun f => if f.fn.id != 0 then f else
      {f with fn := {f.fn with blocks := f.fn.blocks.map fun b =>
        {b with term := {b.term with action := .interrupt},terminator := .interrupt none}}}
    (emitElf only).any fun expected =>
      (selected only).frames.length == 1 && (emitElf {m with frames}).isNone &&
        decide (emitElf {only with frames} = some expected)
  | _ => true

def tests (fixtureBytes : String → IO (List Nat)) : IO Unit := do
  require "x86-64: wrapper, active unwind, guard and sNaN" (ready && pending && bypass && elision)
  for (fixture,calls) in fixtures do
    let bir ← fixtureBytes fixture
    let some m := V31.decodeModule bir | throw (IO.userError s!"v32: {fixture}")
    let some (p,t) := DSO.compile m | throw (IO.userError s!"x86-64 plan: {fixture}")
    let some elf := DSO.emit bir | throw (IO.userError s!"ELF64: {fixture}")
    require s!"ELF64: {fixture}" (decide (Supported m ∧ WellFormed m) && validate m elf &&
      mutation m elf t fixture)
    for ((args,answer),i) in calls.zipIdx do
      let a := load elf p args
      let some r := DSO.check m elf a | throw (IO.userError s!"DSO invocation: {fixture} {i}")
      require s!"DSO result: {fixture} {i}" (returned p r answer &&
        (!(args.flatMap Storage.raw).contains sn || r.out.mxcsr%2 == 1))
  IO.println "Checked ELF64 serialization, System V entry, TLS, guarded and floating returns"

end Checks.X64SharedExec
