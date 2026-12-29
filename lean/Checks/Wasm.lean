import Oath.Wasm

/- Complete modules assembled with wat2wasm 1.0.36. The expected
   definitions and byte offsets come from the separate wasm-objdump
   disassembly. Keep the binary inputs independent of the Lean reader. -/
namespace Checks.Wasm
open Oath.Wasm
set_option backward.match.sparseCases false

-- Export "run" calls the same cold handler at two guards. Function 1
-- has the handler's signature but performs no stores or trap.
def guards : Bytes :=
  [0,97,115,109,1,0,0,0,1,9,2,96,1,127,1,127,96,0,0,3,
   4,3,0,1,1,5,3,1,0,1,7,7,1,3,114,117,110,0,0,10,
   64,3,26,1,2,127,32,0,34,1,69,4,64,16,2,11,32,1,65,5,
   75,4,64,16,2,11,32,1,11,3,0,1,11,31,0,65,0,65,1,54,
   2,0,65,4,65,127,54,2,0,65,8,65,0,54,2,0,65,12,65,0,
   54,2,0,0,11]

def runName : Bytes := [114,117,110]

def guarded : Definition :=
  ⟨0,0,⟨[.i32],[.i32]⟩,⟨[(2,.i32)],
    [.localGet 0,.localTee 1,.numeric 0x45,.branchIf .empty,.call 2,.finish,
     .localGet 1,.int32 5,.numeric 0x4b,.branchIf .empty,.call 2,.finish,.localGet 1,.finish]⟩⟩

def handler : Definition :=
  ⟨2,1,⟨[],[]⟩,⟨[],
    [.int32 0,.int32 1,.access 0x36 ⟨2,0⟩,.int32 4,.int32 (-1),.access 0x36 ⟨2,0⟩,
     .int32 8,.int32 0,.access 0x36 ⟨2,0⟩,.int32 12,.int32 0,.access 0x36 ⟨2,0⟩,
     .unreachable,.finish]⟩⟩

def expected : Entry := ⟨0,[guarded,handler]⟩

-- All twelve standard sections and the custom name section. Imported
-- function 0 is outside the entry closure. The start function initializes
-- memory from passive segment 0; function 3 calls through table 0.
def mixed : Bytes :=
  [0,97,115,109,1,0,0,0,1,9,2,96,0,0,96,1,127,1,127,2,
   7,1,1,104,1,117,0,0,3,4,3,0,1,1,4,4,1,112,0,1,
   5,4,1,1,1,2,6,6,1,127,1,65,0,11,7,19,4,1,116,1,
   0,1,109,2,0,1,103,3,0,3,109,105,120,0,3,8,1,1,9,7,
   1,0,65,0,11,1,2,12,1,2,10,83,3,15,0,65,0,65,0,65,
   1,252,8,0,0,252,9,0,11,7,0,32,0,65,1,106,11,57,0,2,
   64,3,64,32,0,13,1,32,0,14,2,1,0,1,11,11,65,0,65,4,
   65,4,252,10,0,0,65,8,65,0,65,4,252,11,0,63,0,36,0,65,
   0,64,0,26,35,0,40,2,0,65,0,17,1,0,11,11,12,2,1,1,
   68,0,65,12,11,3,119,97,116,0,54,4,110,97,109,101,1,15,3,0,
   1,117,1,4,105,110,105,116,2,3,105,110,99,2,9,4,0,0,1,0,
   2,0,3,0,4,7,2,0,1,118,1,1,105,7,4,1,0,1,103,9,
   4,1,0,1,100]

def mixName : Bytes := [109,105,120]

def mixedOK (m : Module) : Bool :=
  m.funcImports == [0] && m.functions == [0,1,1] && m.start == some 1 &&
  m.tables == [⟨.funcRef,⟨1,none⟩⟩] && m.memories == [⟨1,some 2⟩] &&
  m.globals == [(⟨.i32,true⟩,.int32 0)] && m.exports.length == 4 &&
  m.dataCount == some 2 && m.data.map Data.bytes == [[68],[119,97,116]] &&
  (m.elements matches [⟨.active 0 (.int32 0),.funcRef,[.refFunc 2]⟩]) &&
  m.code.any (fun b => b.ops.contains (.memoryInit 0) && b.ops.contains (.dataDrop 0)) &&
  m.code.any (fun b => b.ops.contains (.brTable [1,0] 1) && b.ops.contains .memoryCopy &&
    b.ops.contains .memoryFill && b.ops.contains .size && b.ops.contains .grow &&
    b.ops.contains (.indirect 1 0))

-- v128 loads, f32x4.add (subopcode 228), a store, scalar floats, a
-- signed i64 immediate and i32x4.extract_lane.
def vector : Bytes :=
  [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,5,
   3,1,0,1,7,5,1,1,118,0,0,10,70,1,68,0,65,0,65,0,
   253,0,4,0,253,12,0,0,128,63,0,0,0,64,0,0,64,64,0,0,
   128,64,253,228,1,253,11,4,0,68,0,0,0,0,0,0,240,191,153,182,
   67,0,0,192,63,148,188,66,191,127,167,106,65,0,253,0,4,0,253,27,
   3,106,11]

def vectorOps : List Instr :=
  [.int32 0,.int32 0,.simd 0 (.memory ⟨4,0⟩),
   .simd 12 (.raw [0,0,128,63,0,0,0,64,0,0,64,64,0,0,128,64]),
   .simd 228 .plain,.simd 11 (.memory ⟨4,0⟩),
   .float64 0xbff0000000000000,.numeric 0x99,.numeric 0xb6,
   .float32 0x3fc00000,.numeric 0x94,.numeric 0xbc,.int64 (-65),.numeric 0xa7,
   .numeric 0x6a,.int32 0,.simd 0 (.memory ⟨4,0⟩),.simd 27 (.lane 3),.numeric 0x6a,.finish]

theorem cold : checkEntry guards runName expected = true := by decide +kernel

theorem framed : (decode mixed).any mixedOK = true ∧
    (readEntry mixed mixName).map (fun e => (e.root,e.members.map Definition.index)) =
      some (3,[1,3,2]) := by decide +kernel

theorem floats : (decode vector).map Module.code = some [⟨[],vectorOps⟩] := by decide +kernel

theorem boundaries :
    u32 [255,255,255,255,15,42] = some (0xffffffff,[42]) ∧
    u32 [128,128,128,128,0] = some (0,[]) ∧
    i32 [128,128,128,128,120] = some (-2147483648,[]) ∧
    i64 [128,128,128,128,128,128,128,128,128,127] = some (-9223372036854775808,[]) ∧
    blockType [255,255,255,255,15] = some (.signature 0xffffffff,[]) := by decide +kernel

end Checks.Wasm
