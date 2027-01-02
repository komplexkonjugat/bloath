import Checks.Support
import Checks.DirectResults
import Checks.Translator
import Checks.X64Elf
import Checks.X64Tests
import Checks.X64Exec
import Checks.X64VectorExec
import Checks.X64ABIExec
import Checks.X64StructuralExec
import Checks.X64StorageExec
import Checks.X64HeapExec
import Checks.X64NumericExec
import Checks.X64SharedExec
import Checks.X64LLVMExec
import Checks.X64LoopsExec
import Checks.X64CallsExec
import Checks.X64FallbackExec
import Oath.BIR.Generic.Decode
import Checks.WasmTests
import Checks.WasmStructuralTests
import Checks.WasmLinearTests
import Checks.WasmHeapTests
import Checks.WasmFloatTests
import Checks.WasmWrapperTests
import Checks.WasmCompleteTests
import Checks.WasmLLVMTests
import Checks.WasmLLVMLoopTests
import Checks.Source
-- Build the shared stock-Init controls before Audit and Refusal.
import Checks.AxiomAudit

/- Real linked v33 envelopes. The offsets below are in the fixtures,
   independent of the offsets computed by the reader. -/
namespace Checks.Envelopes
open Oath.BIR.Generic.V31

private def report (m : Module) : Bool := Id.run do
  let [.callee _] := m.refs | return false
  let [f] := m.frames | return false
  let [p] := f.fn.params | return false
  let [b] := f.fn.blocks | return false
  let [x,y,z] := b.rows | return false
  return m.abi == .report && m.library.isNone && m.entry == 0 &&
    m.types == [.unit,.number ⟨64,true⟩] && f.range == ⟨0,119,271⟩ &&
    p.slot == 0 && p.ty == 1 && f.fn.result == 1 && f.fn.regs == [1,1,1] &&
    f.effects.isSome && (x.op matches .LoadPlace 0 ⟨0,[]⟩) &&
    (y.ownership matches some (.copy 1 (.root ⟨0,[]⟩))) &&
    (z.op matches .Binary 2 1 (0,⟨226,227,.arithmetic⟩) 0 1) &&
    (b.terminator matches .ret 2 (some 0))

private def library (m : Module) : Bool := Id.run do
  let [f,g] := m.frames | return false
  let a::b::_ := f.fn.blocks | return false
  let [_,_,r,_] := b.rows | return false
  let [_,_,trap] := g.fn.blocks | return false
  return m.abi == .library && m.library.isSome && m.entry == 0 &&
    m.types == [.unit,.number ⟨32,false⟩,.slice 1,.boolean,.number ⟨64,false⟩] &&
    f.range == ⟨0,162,546⟩ && g.range == ⟨1,548,810⟩ &&
    (a.terminator matches .branch 3 2 3 none) &&
    (r.op matches .Call 7 1 [.value 5 0,.value 6 0]) && r.instruction.origin == some 6 &&
    (trap.terminator matches .trap 4 (some 0))

-- Add one baked i64 to double. Its solved initializer has the one
-- assertion trap emitted for baked values. Replace the addition with
-- a shorter LoadConstDef and adjust the enclosing frame length.
private def withConstant (src : Bytes) (id root : Nat) : Bytes :=
  let init := [1,0,0,1,0,0,0, 1,0,0,0,0,0,0, 0,1,0,0,
    1,0,5,98,97,107,101,100,0,4,8,0,0, 0,0,0,0,0,0,0,255,0,0,1]
  let tables := [1,2,7,9, 0,0,0,0, 1,1,1] ++ init ++ [1,root,0,1,0,root, 1,1]
  (src.take 103).set 62 2 ++ [0,0,0,0,7] ++ (src.drop 103).take 4 ++ tables ++
    ((src.drop 114).take 109).set 3 149 ++ [1,2,id] ++ src.drop 229

private def constant (m : Module) : Bool := Id.run do
  let [.scalar (.number ⟨64,true⟩) 9] := m.pool | return false
  let [c] := m.consts | return false
  let [f] := m.frames | return false
  let [b] := f.fn.blocks | return false
  let [_,_,r] := b.rows | return false
  return c.id == 1 && c.ty == 1 && c.init.id == 1 && c.root == some 0 &&
    (c.baked matches some (.value 0)) && (r.op matches .LoadConstDef 2 1) &&
    (r.instruction.action matches .baked 2 ⟨0,[(0,.word 9)]⟩)

private def refuse (name : String) (bytes : Bytes) : IO Unit := do
  require s!"v33: {name}" ((decodeModule bytes).isNone && (decode bytes).isNone)

def x64Tests : IO Unit := do
  require "ELF64: linked entry, segments, branch boundaries and relocation targets" X64Elf.sample
  require "ELF64: malformed shared objects and missing exports" X64Elf.refused
  if let some path ← IO.getEnv "OATH_X64_TWICE" then
    require "ELF64: Blood cdylib twice" (X64Elf.bloodTwice (← IO.FS.readBinFile path).data)
  IO.println "Checked ELF64 exports, immutable spans, relocations and branch boundaries"

def wasmAndSourceTests : IO Unit := do
  DirectResults.tests
  Source.tests
  Wasm.tests
  Wasm.Structural.tests
  Wasm.Linear.tests
  Wasm.Heap.tests
  Wasm.Float.tests
  Wasm.Wrappers.tests
  Wasm.Complete.tests
  Wasm.LLVM.tests
  Wasm.Loops.tests

def x64AndWireTests : IO Unit := do
  x64Tests
  X64Tests.tests
  X64Exec.tests
  X64VectorExec.tests
  X64ABIExec.tests
  X64StructuralExec.tests
  X64StorageExec.tests
  X64HeapExec.tests
  X64NumericExec.tests
  X64SharedExec.tests faultBytes
  X64LLVMExec.tests
  X64LoopsExec.tests
  X64CallsExec.tests
  X64FallbackExec.tests
  let a ← faultBytes "double"
  let b ← faultBytes "views/call"
  require "v33 Report: signature, places, ownership, arithmetic and return" ((decodeModule a).any report)
  require "v33 Library: slice, linked call, branch and trap" ((decodeModule b).any library)
  refuse "v32 Report" (a.set 4 32)
  refuse "v32 Library" (b.set 4 32)
  refuse "slot ownership disagrees with BirFrames" (a.set 249 2)
  refuse "removed CellDrop in both the declaration and BirFrames" ((a.set 180 3).set 249 3)
  refuse "unknown fork role" (a.set 246 0)
  refuse "sink fork role" (b.set 482 4)
  -- Replace frame 0's BirFrames at [483,546) with None. Its payload
  -- shrinks from 384 to 322 bytes (LEB128 [194,2]); frame 1 stays intact.
  let stripped := ((b.take 483).set 160 194).set 161 2 ++ [0] ++ b.drop 546
  refuse "linked function without BirFrames" stripped
  -- The two length-prefixed frames occupy [160,546) and [546,810).
  let swapped := b.take 160 ++ (b.drop 546).take 264 ++ (b.drop 160).take 386 ++ b.drop 810
  refuse "mismatched frame ids" swapped
  let reordered := (swapped.set 157 1).set 158 0
  require "v33 Library: physical order is independent of entry and call ids"
    ((decodeModule reordered).any fun m =>
      m.entry == 0 && m.image.frames == [⟨1,162,424⟩,⟨0,426,810⟩] &&
      m.frames.any (fun f => f.fn.id == 0 && f.fn.blocks.any fun block =>
        block.rows.any fun row => row.instruction.frame == 1 && (row.op matches .Call 7 1 _)))
  require "v33 baked constant and load" ((decodeModule (withConstant a 1 0)).any constant)
  refuse "load names the entry instead of a constant" (withConstant a 0 0)
  refuse "dangling baked root" (withConstant a 1 1)
  refuse "self reference in the constant pool" (a.take 107 ++ [1,5,1,0] ++ a.drop 108)
  refuse "truncated second frame" (b.take 809)
  refuse "trailing byte inside frame" ((a.take 271 ++ [0] ++ a.drop 271).set 117 153)
  refuse "trailing byte after plan" (b ++ [0])
  refuse "nonminimal length" (a.take 5 ++ [152,0] ++ a.drop 6)
  refuse "call with an open transfer still needs a callee" ((b.set 394 1).set 390 2)
  for (name,i,v) in [("entry",33,1),("reference tag",63,4),("layout as function",63,1),
      ("scalar tag",106,11),("frame count",116,2),("short frame",117,151),
      ("frame marker",119,177),("RLE state",134,3),("frame id",148,1),
      ("parameter slot",163,1),("ownership register",194,3),("place slot",202,1),
      ("opcode",223,128),("operand type",225,2),("binary tag",226,40),
      ("source register",228,3),("terminator tag",231,6),("name id",273,1)] do
    refuse name (a.set i v)
  for (name,i,v) in [("self-referential slice",145,2),("duplicate definition",158,0),
      ("branch target",356,5),("callee id",390,2),("argument register",393,10),
      ("argument convention",394,3),("missing Library plan",30,1)] do
    refuse name (b.set i v)

def tests : IO Unit := do
  wasmAndSourceTests
  x64AndWireTests

end Checks.Envelopes
