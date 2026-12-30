import Checks.Wasm

/- Complete wat2wasm 1.0.36 outputs. Check the same bytes via kernel
   reduction and the standalone runner, including noncanonical paths. -/
namespace Checks.Wasm.Execution
open Oath.Wasm
set_option backward.match.sparseCases false

-- A recursive triangular sum inside a counting loop. The last block
-- transfers its i32 result through br_table, followed by return.
def counting : Bytes :=
  [0,97,115,109,1,0,0,0,1,6,1,96,1,127,1,127,3,3,2,0,
   0,7,5,1,1,102,0,1,10,68,2,20,0,32,0,4,127,32,0,32,
   0,65,1,107,16,0,106,5,65,0,11,11,45,1,1,127,2,64,3,64,
   32,0,69,13,1,32,1,32,0,16,0,106,33,1,32,0,65,1,107,33,
   0,12,0,11,11,2,127,32,1,32,0,14,1,0,0,11,15,11]

-- f: store 0x12345678, overlap-copy four bytes one byte right, fill
-- the low two bytes and reload. g: grow. r: load with static offset 1.
def pages : Bytes :=
  [0,97,115,109,1,0,0,0,1,6,1,96,1,127,1,127,3,4,3,0,
   0,0,5,4,1,1,1,2,7,13,3,1,102,0,0,1,103,0,1,1,
   114,0,2,10,55,3,38,0,32,0,65,248,172,209,145,1,54,2,0,65,
   1,65,0,65,4,252,10,0,0,65,0,65,171,1,65,2,252,11,0,65,
   0,40,2,0,11,6,0,32,0,64,0,11,7,0,32,0,40,2,1,11]

-- f: divide 0/0, negate, take absolute value, select, reinterpret.
-- v: vector division of four zero lanes, extract lane one, reinterpret.
def arithmetic : Bytes :=
  [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,3,2,0,0,
   7,9,2,1,102,0,0,1,118,0,1,10,50,2,24,0,67,0,0,0,
   0,67,0,0,0,0,149,140,139,67,0,0,0,0,65,1,27,188,11,23,
   0,67,0,0,0,0,253,19,67,0,0,0,0,253,19,253,231,1,253,31,
   1,188,11]

-- The caller subtracts 16 from its stack pointer before calling a cold
-- handler. The restoring addition is skipped by unreachable.
def stackPointer : Bytes :=
  [0,97,115,109,1,0,0,0,1,4,1,96,0,0,3,3,2,0,0,5,
   3,1,0,1,6,7,1,127,1,65,128,8,11,7,5,1,1,102,0,1,
   10,52,2,31,0,65,32,65,9,54,2,0,65,36,65,17,54,2,0,65,
   40,65,1,54,2,0,65,44,65,0,54,2,0,0,11,18,0,35,0,65,
   16,107,36,0,16,0,35,0,65,16,106,36,0,11]

def execute (bs key : Bytes) (args : Stack) (answers : List Answer := []) : Option State := do
  run 160 (← drive answers (← start bs key args))

def returned (n : Nat) (s : State) : Bool :=
  match s.control with
  | .returned [v] => v.ty == .i32 && v.bits == n && !s.store.poisoned
  | _ => false

def faulted (why : Fault) (s : State) : Bool :=
  match s.control with
  | .trapped f => f == why && s.store.poisoned
  | _ => false

def countOK (n answer : Nat) :=
  (execute counting [102] [word .i32 n]).any (returned answer)

def mixedRun : Bool :=
  let init := start mixed mixName [word .i32 1] >>= drive (List.replicate 4 .usual)
  (init.any fun s => s.store.memory.any fun m => m.load 0 1 == some 68) &&
  (execute mixed mixName [word .i32 1]).any fun s =>
    returned 1 s && s.store.data == [[],[]] && s.store.globals == [word .i32 1] &&
    (s.store.memory.any fun m => m.pages == 1 && m.load 12 3 == some 0x746177)

def memoryOK : Bool :=
  (execute pages [102] [word .i32 0]).any fun s =>
    returned 0x3456abab s && (s.store.memory.any fun m => m.load 4 1 == some 0x12)

def growOK : Bool :=
  let grow := execute pages [103] [word .i32 1]
  (grow.any fun s => returned 1 s && s.store.memory.any fun m =>
    m.pages == 2 && m.load 65536 4 == some 0) &&
  ((grow >>= fun s => s.reuse [103] [word .i32 1] >>= run 4).any (returned 0xffffffff)) &&
  (execute pages [103] [word .i32 1] [.usual,.denyGrowth]).any fun s =>
    returned 0xffffffff s && (s.store.memory.any fun m => m.pages == 1)

-- f32x4.div: 0/0, qNaN:7/0, -canonical/0, 0/sNaN:5.
-- Only lanes one and three allow a freely chosen quiet payload.
def mixedNaNs : Bytes :=
  [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,7,5,1,1,109,0,0,10,47,1,45,0,
   253,12,0,0,0,0,7,0,192,127,0,0,192,255,0,0,0,0,253,12,0,0,0,0,0,0,0,0,0,0,0,0,5,0,128,255,
   253,231,1,253,31,1,188,11]

def mixedReply (a c : Nat) := execute mixedNaNs [109] [] [.usual,.usual,
  .payload (pack 32 [a,0xffc00002,c,0x7fc00123])]

def choicesOK : Bool :=
  (execute arithmetic [102] []).any (returned 0x7fc00000) &&
  (execute arithmetic [102] [] [.usual,.usual,.payload 0xffc00000]).any (returned 0x7fc00000) &&
  (execute (((arithmetic.set 37 7).set 39 192).set 40 127) [102] []
    [.usual,.usual,.payload 0xffc00001]).any (returned 0x7fc00001) &&
  (execute arithmetic [118] [] [.usual,.usual,.usual,.usual,
    .payload (pack 32 [0x7fc00000,0xffc00000,0xffc00000,0x7fc00000])]).any (returned 0xffc00000) &&
  (mixedReply 0xffc00000 0x7fc00000).any (returned 0xffc00002) &&
  (execute vector [118] []).any (returned 0x803fffbf)

def abiOK : Bool :=
  (execute guards runName [word .i32 0]).any (fun s => s.trapOK 0 ⟨0,0xffffffff,0⟩) &&
  (execute stackPointer [102] []).any fun s =>
    s.trapOK 32 ⟨8,17,1⟩ && s.store.globals == [word .i32 1008]

-- Each mutation still parses and resolves its indices. The invalid
-- operand stacks must be caught before choosing an arm or making a call.
def illTyped (bs : Bytes) := (decode bs).isSome && (validate bs).isNone

def badStacks : Bool :=
  illTyped (guards.set 50 0x6a) && illTyped (guards.set 50 0x50) &&
  illTyped (guards.set 52 0x7f) && illTyped (guards.set 54 0) &&
  illTyped (mixed.set 131 2) && (start guards runName [word .f32 1]).isNone

def badMemory : Bool :=
  ((execute pages [102] [word .i32 65533]).any fun s =>
    faulted .memory s && s.store.stores.isEmpty && (s.store.memory.any fun m => m.load 65532 4 == some 0)) &&
  (execute pages [114] [word .i32 0xffffffff]).any (faulted .memory) &&
  (execute (mixed.set 86 1) mixName [word .i32 1]).any (faulted .indirect)

def badChoices : Bool :=
  (execute arithmetic [102] [] [.usual,.usual,.payload 0x7f800001]).isNone &&
  (execute arithmetic [102] [] [.usual,.usual,.usual,.payload 0xffc00001]).isNone &&
  (execute arithmetic [118] [] [.usual,.usual,.usual,.usual,
    .payload (pack 32 [0x7fc00003,0xffc00002,0,0x7fc00000])]).isNone

def badPayloads : Bool :=
  (execute arithmetic [102] [] [.usual,.usual,.payload 0xffc00001]).isNone &&
  (execute arithmetic [118] [] [.usual,.usual,.usual,.usual,
    .payload (pack 32 [0x7fc00000,0xffc00002,0xffc00000,0x7fc00000])]).isNone &&
  (mixedReply 0xffc00001 0x7fc00000).isNone && (mixedReply 0xffc00000 0x7fc00001).isNone

def badRecords : Bool :=
  [(48,8),(55,18),(62,2),(69,1)].all fun (i,x) =>
    (execute (stackPointer.set i x) [102] []).any fun s =>
      faulted .unreachable s && !s.trapOK 32 ⟨8,17,1⟩

def noReuse : Bool :=
  (execute stackPointer [102] []).any fun s =>
    s.store.poisoned && (issue s).isNone && (s.reuse [102] []).isNone &&
    (s.store.invoke [102] [] false).isNone && (s.store.invoke [102] [] true).isNone

theorem recursive_loop : countOK 1 1 = true := by decide +kernel
theorem indirect_start : mixedRun = true := by decide +kernel
theorem little_endian : memoryOK = true := by decide +kernel
theorem grow_paths : growOK = true := by decide +kernel
theorem quiet_replies : choicesOK = true := by decide +kernel
theorem cold_abi : abiOK = true := by decide +kernel

end Checks.Wasm.Execution
