import Oath.Wasm.LLVM.Sound
import Checks.WasmStructural

/- Small kernel controls for the symbolic checker. Each edited byte
   remains a valid instruction or immediate. The compiled tests use
   complete compiler modules and release links. -/
namespace Checks.Wasm.LLVM
open Oath.Wasm Oath.Wasm.LLVM
open Oath.Wasm.Structural (sectionBytes lengthen)
open Oath.BIR.Generic (Code FP Produced)
set_option backward.match.sparseCases false

def abi : ABI := ⟨0,[97],[⟨0,32,.i32⟩],.i32⟩
def target : Target := ⟨[97],7,[98],0⟩

-- a : i32 → i32, b : () → i32 (record pointer), c : memory
def file (ops : Bytes) :=
  magic ++ sectionBytes 1 [2,96,1,127,1,127,96,0,1,127] ++
  sectionBytes 3 [2,0,1] ++ sectionBytes 5 [1,1,1,1] ++
  sectionBytes 7 [3,1,97,0,0,1,98,0,1,1,99,2,0] ++
  sectionBytes 10 (2::lengthen (0::ops ++ [11]) ++ [4,0,65,0,11])

def accepts (code : Code) (bs : Bytes) :=
  (abi.launch bs target).any fun w =>
    ((abi.root code target.physical target.base).walk bs.length {} [] w.val).isSome

def mutation (code : Code) (old new : Bytes) :=
  old.length == new.length && ((old.zip new).filter (fun (a,b) => a != b)).length == 1 &&
  accepts code (file old) && (validate (file new)).isSome && !accepts code (file new)

def sum := Structural.rows 0 0 [.copy (.reg 0) (.slot 0) false,.literal 1 3,
  .binary 2 ⟨32,false⟩ 5 0 1,.ret 2]

def arithmetic := mutation sum [32,0,65,3,106] [32,0,65,3,107]

def splitCode := Structural.rows 0 0 [.copy (.reg 0) (.slot 0) false,.literal 1 5,
    .binary 2 ⟨32,false⟩ 23 0 1,.branch 2 1 2] ++
  Structural.rows 0 1 [.literal 3 4,.ret 3] ++ Structural.rows 0 2 [.literal 3 3,.ret 3]

def blocks (test depth : Nat) : Bytes :=
  [2,64,2,64,32,0,65,5,test,13,depth,65,3,15,11,65,4,15,11,65,5]

def condition := mutation splitCode (blocks 73 0) (blocks 75 0)
def destination := mutation splitCode (blocks 73 0) (blocks 73 1)

-- Coalesce the argument and a temporary, then merge the two arms.
def arms := accepts splitCode (file [32,0,34,0,65,5,73,4,127,65,4,5,65,3,11])

def stores (kind owner last : Nat) : Bytes :=
  [65,0,65,kind,54,2,0,65,0,65,2,54,2,4,65,0,65,owner,54,2,8,65,0,65,last,54,2,12,
   65,0,65,2,54,2,16,0]

def trap : Code := [(⟨0,0,0⟩,{action := .trap 4,origin := some 2})]
def code := mutation trap (stores 5 7 0) (stores 4 7 0)
def record := mutation trap (stores 5 7 0) (stores 5 8 0)
def reserved := mutation trap (stores 5 7 0) (stores 5 7 1)

def neutral (k c : Nat) := Structural.rows 0 0 [
  .copy (.reg 0) (.slot 0) false,.fp (.reg 1) (.bitcast .f32 0),.literal 2 c,
  .fp (.reg 3) (.binary .f32 k 1 2),.fp (.reg 4) (.bitcast .f32 3),.ret 4]

def elisions :=
  let bs := file [32,0]
  accepts (Structural.rows 0 0 [.copy (.reg 0) (.slot 0) false,.ret 0]) bs &&
  [(18,0x3f800000),(16,0x80000000),(17,0),(19,0x3f800000)].all fun (k,c) =>
    !(accepts (neutral k c) bs)

def controls := [arithmetic,condition,destination,arms,code,record,reserved,elisions]

theorem signaling :
    Produced .f32 FP.f32.nan 0x7fc00123 ∧
    ∀ k b, k < 21 → ¬Produced .f32 (FP.f32.binary k 0x7f800123 b) 0x7f800123 := by
  refine ⟨.inr ⟨rfl,by decide,by decide⟩,fun k b lt => ?_⟩
  exact (Neutral.reject (a := 0x7f800123) (f := .f32) (by decide) lt b).2

end Checks.Wasm.LLVM
