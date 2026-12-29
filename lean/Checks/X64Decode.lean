import Oath.X64

namespace Checks.X64Decode
open Oath.X64
set_option backward.match.sparseCases false

deriving instance DecidableEq for Bits, Address, Operand

-- Construct syntax directly, without using the instruction reader.
def add : Inst :=
  ⟨⟨⟨[],0xc5,0xec,0x58⟩,⟨3,1,3⟩,⟨0,0,0⟩,0,0⟩,
    ⟨.addps,[.vec 1 256,.vec 2 256,.vec 3 256]⟩,
    by
      simp only [Fields.codec,Header.codec,Codec.parts,Codec.seq,Codec.leader,Codec.word,Bits.codec]
      decide +kernel,
    rfl,by decide +kernel⟩

-- OR qword ptr [r12 + 4*r9 - 8], 5
def update : Inst :=
  ⟨⟨⟨[0x4b],0x83,0,0⟩,⟨1,1,4⟩,⟨2,1,4⟩,248,5⟩,
    ⟨.or,[.mem ⟨false,some 12,some 9,4,-8⟩ 64,.imm 5 8]⟩,
    by
      simp only [Fields.codec,Header.codec,Codec.parts,Codec.seq,Codec.leader,Codec.word,Bits.codec]
      decide +kernel,
    rfl,by decide +kernel⟩

theorem constructed :
    encode add = [0xc5,0xec,0x58,0xcb] ∧ encode update = [0x4b,0x83,0x4c,0x8c,0xf8,5] ∧
    decode [0xc5,0xec,0x58,0xcb] = some add ∧
    decode [0x4b,0x83,0x4c,0x8c,0xf8,5] = some update :=
  ⟨rfl,rfl,decode_encode add,decode_encode update⟩

def operands (bs : Octets) := (decode bs).map (·.operation.operands)

theorem registers :
    operands [0x88,0xe0] = some [.reg 0 8,.reg 0 8 true] ∧
    operands [0x40,0x88,0xe0] = some [.reg 0 8,.reg 4 8] ∧
    operands [0xc4,0x63,0x1d,0x4a,0xc3,0x20] =
      some [.vec 8 256,.vec 12 256,.vec 3 256,.vec 2 256] ∧
    operands [0xc4,0x43,0x79,4,0xd0,13] = some [.vec 10 128,.vec 8 128,.imm 13 8] ∧
    operands [0x48,0x8b,4,0x25,8,0,0,0] =
      some [.reg 0 64,.mem ⟨false,none,none,1,8⟩ 64] := by decide +kernel

def edge (bs : Octets) := (decode bs).bind (·.edge 0x1000)

theorem targets :
    edge [0x75,0xfe] = some (.branch 0x1000) ∧
    edge [0xe8,4,0,0,0] = some (.call 0x1009) ∧
    edge [0xff,0x15,0xfc,0xff,0xff,0xff] = some (.indirect 0x1002) ∧
    edge [0x83,0x3d,4,0,0,0,1] = some (.reference 0x100b) ∧
    edge [0xc5,0xfc,0xc2,5,4,0,0,0,0] = some (.reference 0x100d) := by decide +kernel

def pad : Octets := List.replicate 6 0x66 ++ [0x2e,0x0f,0x1f,0x84,0,0,0,0,0]

theorem slices :
    (decodeAt #[0xcc,0x48,0x89,0xe5,0xc3] 1 4).map encode = some [0x48,0x89,0xe5] ∧
    (decode pad).map Inst.length = some 15 ∧
    (decodeStream 0x1000 [0x75,1,0xc3,0x0f,0x0b]).map (List.map Line.pc) =
      some [0x1000,0x1002,0x1003] := by decide +kernel

def invalid (cases : List Octets) := cases.all (fun bs => (decode bs).isNone)

end Checks.X64Decode
