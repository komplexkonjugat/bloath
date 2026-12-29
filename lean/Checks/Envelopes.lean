import Checks.Runner
import Checks.Translator
import Checks.X64Elf
import Checks.X64Tests
import Oath.BIR.Generic.Decode
import Checks.WasmTests

/- Real linked v31 envelopes. The offsets below are in the fixtures,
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
    m.types == [.unit,.number ⟨64,true⟩] && f.range == ⟨0,119,270⟩ &&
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
    f.range == ⟨0,162,545⟩ && g.range == ⟨1,547,808⟩ &&
    (a.terminator matches .branch 3 2 3 none) &&
    (r.op matches .Call 7 1 [.value 5 0,.value 6 0]) && r.instruction.origin == some 6 &&
    (trap.terminator matches .trap 4 (some 0))

-- Add one baked i64 to double. Its solved initializer has the one
-- assertion trap emitted for baked values. Replace the addition with
-- a shorter LoadConstDef and adjust the enclosing frame length.
private def withConstant (src : Bytes) (id root : Nat) : Bytes :=
  let init := [1,0,0,1,0,0,0, 1,0,0,0,0,0,0, 0,1,0,0,
    1,0,5,98,97,107,101,100,0,4,8,0,0, 0,0,0,0,0,0,0,255,0,0]
  let tables := [1,2,7,9, 0,0,0,0, 1,1,1] ++ init ++ [1,root,0,1,0,root, 1,1]
  (src.take 103).set 62 2 ++ [0,0,0,0,7] ++ (src.drop 103).take 4 ++ tables ++
    ((src.drop 114).take 109).set 3 148 ++ [1,2,id] ++ src.drop 229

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
  require s!"v31: {name}" ((decodeModule bytes).isNone && (decode bytes).isNone)

def x64Tests : IO Unit := do
  require "ELF64: linked entry, segments, branch boundaries and relocation targets" X64Elf.sample
  require "ELF64: malformed shared objects and missing exports" X64Elf.refused
  if let some path ← IO.getEnv "OATH_X64_TWICE" then
    require "ELF64: Blood cdylib twice" (X64Elf.bloodTwice (← IO.FS.readBinFile path).data)
  IO.println "Checked ELF64 exports, immutable spans, relocations and branch boundaries"

def tests : IO Unit := do
  Wasm.tests
  x64Tests
  X64Tests.tests
  let a ← faultBytes "double"
  let b ← faultBytes "views/call"
  require "v31 Report: signature, places, ownership, arithmetic and return" ((decodeModule a).any report)
  require "v31 Library: slice, linked call, branch and trap" ((decodeModule b).any library)
  refuse "BirFrames says CellDrop for an Ordinary slot" (a.set 248 3)
  -- Replace frame 0's BirFrames at [482,545) with None. Its payload
  -- shrinks from 383 to 321 bytes (LEB128 [193,2]); frame 1 stays intact.
  let stripped := (b.take 482).set 160 193 ++ [0] ++ b.drop 545
  refuse "linked function without BirFrames" stripped
  -- The two length-prefixed frames occupy [160,545) and [545,808).
  let swapped := b.take 160 ++ (b.drop 545).take 263 ++ (b.drop 160).take 385 ++ b.drop 808
  refuse "mismatched frame ids" swapped
  let reordered := (swapped.set 157 1).set 158 0
  require "v31 Library: physical order is independent of entry and call ids"
    ((decodeModule reordered).any fun m =>
      m.entry == 0 && m.image.frames == [⟨1,162,423⟩,⟨0,425,808⟩] &&
      m.frames.any (fun f => f.fn.id == 0 && f.fn.blocks.any fun block =>
        block.rows.any fun row => row.instruction.frame == 1 && (row.op matches .Call 7 1 _)))
  require "v31 baked constant and load" ((decodeModule (withConstant a 1 0)).any constant)
  refuse "load names the entry instead of a constant" (withConstant a 0 0)
  refuse "dangling baked root" (withConstant a 1 1)
  refuse "self reference in the constant pool" (a.take 107 ++ [1,5,1,0] ++ a.drop 108)
  refuse "truncated second frame" (b.take 807)
  refuse "trailing byte inside frame" ((a.take 270 ++ [0] ++ a.drop 270).set 117 152)
  refuse "trailing byte after plan" (b ++ [0])
  refuse "nonminimal length" (a.take 5 ++ [152,0] ++ a.drop 6)
  refuse "call with an open transfer still needs a callee" ((b.set 394 1).set 390 2)
  for (name,i,v) in [("entry",33,1),("reference tag",63,4),("layout as function",63,1),
      ("scalar tag",106,11),("frame count",116,2),("short frame",117,150),
      ("frame marker",119,177),("RLE state",134,3),("frame id",148,1),
      ("parameter slot",163,1),("ownership register",194,3),("place slot",202,1),
      ("opcode",223,127),("operand type",225,2),("binary tag",226,37),
      ("source register",228,3),("terminator tag",231,6),("name id",272,1)] do
    refuse name (a.set i v)
  for (name,i,v) in [("self-referential slice",145,2),("duplicate definition",158,0),
      ("branch target",356,5),("callee id",390,2),("argument register",393,10),
      ("argument convention",394,3),("missing Library plan",30,1)] do
    refuse name (b.set i v)

end Checks.Envelopes
