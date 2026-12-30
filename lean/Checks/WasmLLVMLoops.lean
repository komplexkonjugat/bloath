import Oath.Wasm.LLVM.Loops.Sound

/- Small instruction controls. These use the same dispatch, equations
   and rebound checks as the compiled release tests, without unfolding
   a whole compiler module in the kernel. -/
namespace Checks.Wasm.Loops
open Oath.Wasm Oath.Wasm.LLVM Oath.Wasm.LLVM.Loops
set_option backward.match.sparseCases false

def image : Image :=
  let m : Memory := ⟨1,1,by decide,by decide,fun _ => 0⟩
  ⟨⟨{},some m,[],[],[],false,[]⟩,m,40⟩

def state (xs : List E) : T :=
  let f : Definition := ⟨0,0,⟨[],[.i32]⟩,⟨[],[.finish]⟩⟩
  {frame := ⟨f,[],[],xs.map (fun x => ⟨.i32,x⟩),[]⟩,globals := []}

def advanceBy (d : Nat) :=
  let v : Rotation := ⟨true,6,9,7,3,2,0,5,Rotation.item⟩
  let actual := add Rotation.ptr (.num d)
  let t := (state []).locals [(0,⟨.i32,actual⟩)]
  fromRegs t (v.ports image Rotation.j Rotation.item (inc Rotation.j) (add Rotation.ptr (.num 4)))

def stride := advanceBy 4 && !advanceBy 8

def backedge (d : Nat) :=
  (Oath.Wasm.LLVM.Loops.Plan.latch 6 [.localGet 2,.localGet 6,.int32 d,
    .numeric 0x6a,.localTee 6,.numeric 0x47,.brIf 0]).any equalityLatch

def latch := backedge 1 && !backedge 2

def fixture : Owned := ⟨0,1,3,2,1,2,3,0,64,16,4,12,0,3,1,some 0⟩

def store (opcode offset : Nat) :=
  (T.write image fixture.writes (state [Owned.byteOr,add fixture.base Owned.row])
    opcode ⟨0,offset⟩).isSome

def footprint := store 0x3a 0 && !store 0x3a 1 && !store 0x36 0

def midpoint :=
  (T.pair Search.laws 0x76 .i32 Search.diff (.num 1)).isSome &&
  (T.pair Search.laws 0x76 .i32 Search.diff (.num 2)).isNone &&
  (T.pair Search.laws 0x76 .i32 Search.band (.num 1)).isNone

def arm (x : E) :=
  let pred := lt Search.item Search.key
  let s := state [pred,x,Search.hi]
  (T.select image [.test pred false] s).any fun t =>
    decide (t.val.frame.stack = [⟨.i32,Search.takeHi false⟩])

def select := arm Search.mid && !arm Search.lo

def bitTest (m k : Nat) :=
  let column := reduce fixture.packed (E.make (.band 32) Owned.index (.num m))
  (T.pair fixture.packed 0x74 .i32 (.num 1) column.val).isSome &&
    (T.pair fixture.packed 0x76 .i32 Owned.index (.num k)).isSome

def packed := bitTest 7 3 && !bitTest 6 3 && !bitTest 7 2

def controls := [stride,latch,footprint,midpoint,select,packed]

end Checks.Wasm.Loops
