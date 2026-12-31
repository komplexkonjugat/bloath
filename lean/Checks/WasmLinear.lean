import Oath.Wasm.Linear.Sound
import Checks.WasmStructural

namespace Checks.Wasm.Linear
open Oath.Wasm Oath.Wasm.Structural Oath.Wasm.Structural.Linear
open Oath.BIR.Generic (Action Shape)
set_option backward.match.sparseCases false

def full2 : Shape := ⟨32,.owned 2⟩

-- A small closed program keeps the offset controls independent of the
-- fixture files. Both accesses are in bounds, so their checks can be
-- erased. Each edit below is still a valid typed Wasm program.
def cells : Image :=
  let code := Structural.rows 0 0 [.literal 0 0,.literal 1 11,.array 2 (some 32) [0,1],
    .copy (.slot 0) (.reg 2) false,.guard (.store 0 0 1 full2) .proved,
    .guard (.load 3 0 0 full2) .proved,.ret 3]
  ⟨⟨0,[⟨0,0,1,4⟩],code⟩,⟨1,16⟩,
    [(0,⟨[.owned .full 2,.scalar,.scalar,.owned .full 2,.scalar],[],16⟩)]⟩

def edit (old new : Bytes) : Bytes → Option Bytes
  | [] => none
  | b::bs =>
    if (b::bs).take old.length == old then some (new ++ (b::bs).drop old.length)
    else (edit old new bs).map (b :: ·)

def refused (old new : Bytes) :=
  (Oath.Wasm.Structural.Linear.emit cells).any fun bs =>
    (edit old new bs).any fun other =>
      (validate other).isSome && !Oath.Wasm.Structural.Linear.check cells other

def loadOffset := refused [0x35,0,0] [0x35,0,4]
def storeOffset := refused [0x3e,0,0] [0x3e,0,4]
def stride := refused [0x42,4,0x7e,0x7c,0xa7] [0x42,8,0x7e,0x7c,0xa7]
def width := refused [0x35,0,0] [0x33,0,0]

def wrongShape : Bool :=
  let l := Layout.mk 0 1 1 2
  let d : Linear.Plan := ⟨[.view none,.scalar,.scalar],[0],0⟩
  (selectAccess d l 0 ⟨32,.slice none⟩).isSome &&
    (selectAccess d l 0 ⟨16,.slice none⟩).isNone &&
    (selectAccess d l 0 ⟨32,.slice (some 1)⟩).isNone &&
    (memoryCmd d l (.guard (.store 0 1 0 ⟨32,.slice none⟩) .checked)).isNone

-- Exercise the emitted descriptor expression as well as the layout
-- predicate. Use the entire Wasm32 address space for the endpoint tests.
def descriptorCases : Bool :=
  let s : Space := ⟨65536,2^32⟩
  let accepts := fun b n => mapped s b n && (descriptor s none).eval (inputs b n) == some 0
  let rejects := fun b n => !mapped s b n && (descriptor s none).eval (inputs b n) == some 1
  accepts 0 0 && accepts 16 536870911 && accepts (2^32-5) 1 &&
    rejects 16 536870912 && rejects (2^32-4) 1 && rejects (2^32-3) 1 &&
    rejects 0 1 && rejects 12 1 && rejects 16 (2^32) && rejects (2^64-4) 1

-- Both frames own memory. On return the first activation must read 11,
-- even though its callee overwrote the same relative cell with 29.
def nested (budget : Nat) : Image :=
  let frame := fun n => Linear.Plan.mk
    [.owned .full 2,.scalar,.scalar,.owned .full 2,.scalar,.scalar] [] n
  let writes := fun n => [Action.literal 0 0,.literal 1 n,.fill 2 2 1 32,
    .copy (.slot 0) (.reg 2) false]
  let reads := [Action.guard (.load 4 0 0 full2) .checked,.ret 4]
  let code := Structural.rows 0 0 (writes 11 ++ [.direct 3 32 1 [] []] ++ reads) ++
    Structural.rows 1 0 (writes 29 ++ reads)
  ⟨⟨0,[⟨0,0,1,5⟩,⟨1,0,1,5⟩],code⟩,⟨1,65504⟩,[(0,frame budget),(1,frame 16)]⟩

def overlap :=
  let s : Space := ⟨1,65504⟩
  reserve s 65536 16 == some 65520 && reserve s 65520 16 == some 65504 &&
    (reserve s 65520 17).isNone && (reserve s 65537 16).isNone &&
    !(mapped s 65501 1) && mapped s 65500 1 &&
    (Oath.Wasm.Structural.Linear.emit (nested 31)).isNone

def tiny : Bool :=
  (Oath.Wasm.Structural.Linear.emit cells).any fun bs =>
    (Structural.source cells.p [] == some (.returned 11)) &&
      (Structural.target bs [] == some (.returned 11))

theorem extent_cases : descriptorCases = true := by decide +kernel
theorem cells_result : tiny = true := by decide +kernel

end Checks.Wasm.Linear
