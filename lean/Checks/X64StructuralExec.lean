import Checks.X64Structural
import Checks.Translator
import Checks.Support

namespace Checks.X64StructuralExec
open Oath.X64 Oath.X64.Structural Checks.X64Structural
open Oath.BIR.Generic (Integer Arithmetic)

abbrev Calls := List (List Nat × Outcome)

def fixtures : List (String × Calls) := [
  ("double",[([17],.normal 34),([2^62],.trap 0)]),
  ("midpoint_u32",[([7,100],.normal 53),([9,8],.trap 4),([0,2^32-1],.normal (2^31-1))]),
  ("repeated",[([0],.normal 0),([3],.normal 6)]),
  ("nested",[([0],.normal 0),([41],.normal 41),([101],.trap 4)]),
  ("recede_move",[([4],.normal 1),([0],.trap 4)]),
  ("recede_chain",[([3],.normal 1),([0],.trap 4)]),
  ("bisect",[([1],.normal 2),([5],.normal 10)])]

-- Use all six integer argument registers and two stack arguments.
-- Reverse the binding table and permute the parameter slots.
def eight : Program :=
  let widths := List.replicate 8 8
  let order := [7,6,5,4,3,2,1,0]
  let first := (List.range 8).map fun i => Oath.BIR.Generic.Action.copy (.reg i) (.slot i) false
  let args := (List.range 8).map fun i => param i i 8
  ⟨0,[⟨0,List.range 8,widths,widths,8⟩,⟨1,order,widths,[8,8,8],8⟩],
    block 0 0 (first ++ [.direct 0 8 1 args [],.ret 0]) ++
    block 1 0 [.copy (.reg 0) (.slot 0) false,.copy (.reg 1) (.slot 7) false,
      .binary 2 u8 6 0 1,.ret 2]⟩

def arithmeticCases : List (String × Program × Calls) :=
  let test := fun name (t : Integer) (op : Arithmetic) calls => (name,checkedOp t op,calls)
  let s8 : Integer := ⟨8,true⟩
  let s64 : Integer := ⟨64,true⟩
  [test "add" u8 .add [([255,1],.trap 0),([1,2],.normal 3)],
   test "sub" ⟨16,false⟩ .sub [([0,1],.trap 0)],
   test "mul" ⟨64,false⟩ .mul [([2^63,2],.trap 0),([7,9],.normal 63)],
   test "imul" s8 .mul [([128,255],.trap 0),([255,4],.normal 252)],
   test "neg" ⟨32,true⟩ .neg [([2^31,0],.trap 0)],
   test "div" s64 .div [([2^63,2^64-1],.trap 0),([19,0],.trap 1),([2^64-7,3],.normal (2^64-2))],
   test "rem" s8 .rem [([128,255],.trap 0),([249,3],.normal 255)],
   test "shl" u8 .shl [([131,1],.normal 6),([1,8],.trap 2)],
   test "shr" s64 .shr [([2^64-3,1],.normal (2^64-2)),([2,256],.trap 2)],
   ("and",pair u8 (.binary 2 u8 9 0 1),[([13,7],.normal 5)]),
   ("or",pair u8 (.binary 2 u8 10 0 1),[([13,7],.normal 15)]),
   ("xor",pair u8 (.binary 2 u8 11 0 1),[([13,7],.normal 10)]),
   ("signed",pair s8 (.binary 2 s8 23 0 1) 1,[([255,1],.normal 1)]),
   ("wrap",pair u8 (.binary 2 u8 34 0 1),[([5,9],.normal 10)])]

def cases : List (String × Program × Calls) :=
  [("loops",loops,[([2,3],.normal 6),([3,0],.normal 0)]),
   ("recursive",recursive,[([0],.normal 0),([4],.normal 10)]),
   ("unwind",sum (.trap 5),[([4],.trap 5)]),
   ("eight",eight,[([11,2,3,4,5,6,7,8],.normal 3)])] ++ arithmeticCases

def suite (test : String → Option Oath.BIR.Generic.V31.Bytes → Program → Calls → IO Unit) : IO Unit := do
  for (name,inputs) in fixtures do
    let bytes ← faultBytes name
    let some p := Program.read bytes | throw (IO.userError s!"scalar entry: {name}")
    test name (some bytes) p inputs
  for (name,p,inputs) in cases do test name none p inputs

def tests : IO Unit := do
  require "x86-64: changed offset and dropped recursive call" (badOffset && droppedCall)
  require "x86-64: wrong trap code, clobber and unaligned frame" (badCode && brokenFrame)
  suite fun name bytes p inputs => do
    let some t := Structural.emit base p | throw (IO.userError s!"x86-64 emission: {name}")
    for (args,answer) in inputs do
      let r := match bytes with
        | some bir => certify base bir (host t args) t.lines.length 2048
        | none => verify base p t (host t args) t.lines.length 2048
      require s!"x86-64: {name} {args}" (decide (r.map (·.answer) = some answer))
  IO.println "Checked structural x86-64 emission, scalar traps, nested loops, calls and recursion"

end Checks.X64StructuralExec
