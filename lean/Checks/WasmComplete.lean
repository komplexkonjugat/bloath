import Oath.Wasm.Complete.Sound
import Checks.WasmHeap
import Checks.WasmFloat
import Checks.WasmWrappers

/- Small kernel controls for the unified linker. In every case require
   an accepted original, exactly one changed byte and a second *valid*
   Wasm module. A parser refusal would fail the control. -/
namespace Checks.Wasm.Complete
open Oath.Wasm Oath.Wasm.Structural.Complete
open Oath.Wasm.Structural (signatureOf)
set_option backward.match.sparseCases false

def padded : Oath.Wasm.Structural.Wrappers.Sibling :=
  ⟨some [115],signatureOf 0,[0x88,0,0,2,0x40,1,11,0x42,43,11]⟩

def guards : Bundle := ⟨Wrappers.guarded,[Wrappers.spec],[],[padded]⟩
def sum : Bundle := ⟨⟨Structural.doubling,⟨1,16⟩,[]⟩,[⟨0,[97],[(0,.word 64)]⟩],[],[]⟩
def cells : Bundle := ⟨Linear.cells,[⟨0,[97],[]⟩],[],[]⟩
def slice : Bundle :=
  let code := Structural.rows 0 0 [.literal 0 0,.guard (.load 1 0 0 ⟨32,.slice none⟩) .checked,.ret 1]
  let plan := Oath.Wasm.Structural.Linear.Plan.mk [.view none,.scalar,.scalar] [0] 0
  ⟨⟨⟨0,[⟨0,1,1,2⟩],code⟩,⟨1,65536⟩,[(0,plan)]⟩,[⟨0,[97],[(0,.view none)]⟩],[],[]⟩

def root (a : Leaf) : Bundle := ⟨⟨⟨0,[],[]⟩,⟨5,16⟩,[]⟩,[],[a],[]⟩
def heap (g : Oath.Wasm.Structural.Heap.Image) := root ⟨.heap,g.p,⟨7,[97],[]⟩,[]⟩
def fp (g : Oath.Wasm.Structural.Float.Image) :=
  root ⟨.registers,g.p,⟨7,[97],[(0,.word 32)]⟩,g.widths⟩

def refused (p : Bundle) (old new : Bytes) :=
  (Oath.Wasm.Structural.Complete.emit p).any fun bs => (Linear.edit old new bs).any fun other =>
    bs.length == other.length && ((bs.zip other).filter (fun (x,y) => x != y)).length == 1 &&
    Oath.Wasm.Structural.Complete.check p bs && (validate other).isSome &&
      !Oath.Wasm.Structural.Complete.check p other

def arithmetic := refused sum [0x20,1,0x20,1,0x7c] [0x20,1,0x20,1,0x7d]
def branch := refused guards [0x42,0,0x21,0,1] [0x42,1,0x21,0,1]
def memory := refused cells [0x3e,0,0] [0x3e,0,4]
def view := refused slice [0x35,0,0] [0x33,0,0]
def byte := refused (heap Heap.sample) [0x31,0,0] [0x31,0,1]
def service := refused (heap Heap.lifecycle) [1,0x10,1,0x21] [1,0x10,0,0x21]
def scalar := refused (fp (Float.neutral .f32 18 Float.one32)) [0x94,0xbc] [0x92,0xbc]
def simd := refused (fp Float.products) [0x94,0xbc] [0x92,0xbc]
-- drop consumes the right operand and leaves the signaling bits intact.
def elision := refused (fp (Float.neutral .f32 16 0x80000000)) [0x92,0xbc] [0x1a,0xbc]
def wrapper := refused (fp Float.products) [0x5a,4,0x40] [0x54,4,0x40]
def record := refused guards [0x42,5,0x42,9,0x42,7,0x10,1] [0x42,5,0x42,8,0x42,7,0x10,1]
def reserved := refused guards [0x41,12,0x41,0,0x36] [0x41,12,0x41,1,0x36]
def latch := refused guards [0x42,0,0x24,0] [0x42,1,0x24,0]
def exportIndex := refused guards [1,101,0,2] [1,101,0,0]
def sibling := refused guards [0x88,0,0,2,0x40,1,11,0x42,43,11] [0x88,0,0,2,0x40,1,11,0x42,44,11]

def controls := [arithmetic,branch,memory,view,byte,service,scalar,simd,elision,
  wrapper,record,reserved,latch,exportIndex,sibling]

theorem quieting :
    signaling .f32 Float.s32 ∧ Oath.BIR.Generic.Produced .f32 0x7fc00000 0x7fc00123 ∧
      permits .f32 .f32 0x7fc00000 0x7fc00123 (fun _ => canonicalPair .f32 Float.s32 0x80000000) ∧
      ¬Oath.BIR.Generic.Produced .f32 0x7fc00000 Float.s32 := by
  refine ⟨⟨by decide,by decide⟩,.inr ⟨rfl,by decide,by decide⟩,by decide +kernel,?_⟩
  exact (no_elision (tag := 16) (f := .f32) (by decide) 0x80000000
    (x := Float.s32) ⟨by decide,by decide⟩).2.1

end Checks.Wasm.Complete
