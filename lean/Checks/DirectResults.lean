import Checks.Runner
import Checks.Translator
import Oath.BIR.Generic.CallReference

/- Standalone v33 Report links from `pin` followed by `prove --emit-bir`.
   Change just the operand in the original wire, leaving the signature
   and entry intact. Both sides must still decode and reconstruct. -/
namespace Checks.DirectResults
open Oath.BIR Oath.BIR.Generic Oath.BIR.Generic.Recursion

-- The division in reframe360's Stitcher.add_strip (3268767), with
-- width : u64 and the module constant CELL : u64 = 8.
private def count :=
  "4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b6e6f776e2d6c696e75782d676e75020089b4bde793d78ed2b301e1b4a8e5ffa8b4c18a01dbf0c895d1eba6cd950198d7f5aa89a2e1c79e0100c4f0e4eef3edbe850991b586d3f1cccf8a9e01d8faa3bbaa9eab882adee7bb86d09dfcf3e60102000203010203080000000001010101000001000000010000000000000001000001000562616b6564000408000000000000000000ff00000101000001000001010100019201b2010300000000000001000001000101030000000000000000000000000000000000000001066c6f63616c30000100010100066c6f63616c3001020100000003010101010002623003000102010001000001020100000001012201000000000001000502011e01000000030201000000000000000000ff000001010100030000000000000001030000000000000100020100000200186f6174685f696e7075743a6578616d706c652e636f756e7401176f6174685f696e7075743a6578616d706c652e43454c4c0000"

-- Hemoglobin Key.is_index (8b44978), bits & 2147483648u32 != 0u32.
private def indexed :=
  "4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b6e6f776e2d6c696e75782d676e750100f1afbd96a6daa1b5da01c888cecd85b3c5b72c9dc8e9ebd894b6aa9701f3ae8bd8dee5a39f61030002020100000000000000010001c101b2010500000000000000000000010000010001010500000000000000000000000000000000000000000000000000000001066c6f63616c30000100020100066c6f63616c30010201000000050101010102010002623005000103000002028080808008000001020100000001022201000000000001010502010901000000000104000302020000000001000504011602030000030401000000000000000000ff0000010101000500000000000000000001050000000000000000000001000401000001001a6f6174685f696e7075743a6578616d706c652e696e64657865640000"

private def check (name hex : String) (input result : Ty) (offset before after : Nat)
    (cases : List (Nat × Nat × Nat)) : IO Unit := do
  let wire := (← unhex hex).data.toList.map UInt8.toNat
  let entry := s!"oath_input:example.{name}".toList.map Char.toNat
  let c : Reference.Request := ⟨entry,entry,input,result,⟨0,2^input.bits-1⟩,0⟩
  require s!"{name}: expected operand" (wire[offset]? == some before)
  let some a := Side.recover wire entry 128 | throw (IO.userError s!"{name}: original")
  let some b := Side.recover (wire.set offset after) entry 128 | throw (IO.userError s!"{name}: mutant")
  require s!"{name}: same signature, different quoted runs"
    (decide (Direct.shape c a.signature b.signature) &&
      !decide (Direct.shape c a.signature {b.signature with result := .u8}) &&
      Direct.run (Direct.family c a) != Direct.run (Direct.family c b))
  for (x,y,z) in cases do
    let eval := fun side => (Direct.family c side).run (Scalar.Bounded.inputs x) 0
    require s!"{name}: at {x}" (eval a == .returned y && eval b == .returned z)

def tests : IO Unit := do
  check "indexed" indexed .u32 .bool 261 22 21 [(0,0,1),(2^31-1,0,1),(2^31,1,0)]
  check "count" count .u64 .u64 150 8 9 [(0,0,0),(8,1,0),(9,1,1)]
  require "no scalar projection for a missing or non-word initializer"
    ((Scalar.project (.baked 0 ⟨1,[(0,.word 8)]⟩)).isNone &&
     (Scalar.project (.baked 0 ⟨0,[(0,.text [8])]⟩)).isNone)

end Checks.DirectResults
