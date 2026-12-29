import Oath.X64.Assemble

/- Scalar instruction selection. Each cell holds the zero-extended BIR
   encoding, including for signed values. The ALU reads RAX and RCX,
   returns RAX, and may destroy RDX and flags. No live value spans a
   call in a volatile register. -/
namespace Oath.X64.Structural
open Oath.BIR.Generic (Integer Arithmetic Site)
set_option backward.match.sparseCases false

def jump (l : Label) : Part := .rel .jump l
def whenCC (cc : Nat) (l : Label) : Part := .rel (.cc cc) l

def mov (r v : Nat) : Part := .fixed (field [0x48] (0xb8+r) (imm := v))

def modReg (op ext rm : Nat) (ps : Octets := [0x48]) (imm : Nat := 0) : Part :=
  .fixed (field ps op ⟨3,ext,rm⟩ imm)

-- Use disp32 even for small frames. The SIB index 4 encodes no index.
def cell (store : Bool) (r off : Nat) : Part :=
  .fixed (field [if r < 8 then 0x48 else 0x4c] (if store then 0x89 else 0x8b)
    ⟨2,r%8,4⟩ 0 off ⟨0,4,4⟩)

def load := cell false
def save := cell true

def scalar (w : Nat) := [1,8,16,32,64].contains w

def sizePrefix (w : Nat) : Octets :=
  if w == 64 then [0x48] else if w == 16 then [0x66] else []

def sized (w op ext rm : Nat) : Part :=
  modReg (if w == 8 then op else op+1) ext rm (sizePrefix w)

def narrow (w : Nat) : Asm :=
  match w with
  | 1 => [modReg 0x83 4 0 [] 1]
  | 8 => [modReg 0x1b6 0 0 []]
  | 16 => [modReg 0x1b7 0 0 []]
  | 32 => [modReg 0x89 0 0 []]
  | _ => []

def extend (w r : Nat) : Asm :=
  match w with
  | 8 => [modReg 0x1be r r]
  | 16 => [modReg 0x1bf r r]
  | 32 => [modReg 0x63 r r]
  | _ => []

-- Test both operands at their original width before IDIV. Remainder
-- must take the same overflow edge as quotient, even for narrow words.
def divide (k : Site) (t : Integer) (rem : Bool) : Asm :=
  let start := Label.localAt k 0
  let zero := [modReg 0x85 1 1,whenCC 4 (.fault k.definition 1)]
  let body := if t.signed then
    [mov 2 (t.modulus/2),modReg 0x39 2 0,whenCC 5 start,
      mov 2 (t.modulus-1),modReg 0x39 2 1,whenCC 4 (.fault k.definition 0),.mark start] ++
      extend t.bits 0 ++ extend t.bits 1 ++ [.fixed (field [0x48] 0x99),modReg 0xf7 7 1]
    else [mov 2 0,modReg 0xf7 6 1]
  zero ++ body ++ (if rem then [modReg 0x89 2 0] else []) ++ narrow t.bits

-- The hardware masks CL. Checked shifts compare the entire count
-- first. Wrapping shifts mask explicitly for 8 and 16 bit operands.
def shiftBy (k : Site) (t : Integer) (left check : Bool) : Asm :=
  let count := if check then
      [modReg 0x83 7 1 [0x48] t.bits,whenCC 3 (.fault k.definition 2)]
    else [modReg 0x83 4 1 [] (t.bits-1)]
  count ++ [sized t.bits 0xd2 (if left then 4 else if t.signed then 7 else 5) 0] ++ narrow t.bits

def arithmetic (k : Site) (t : Integer) (op : Arithmetic) (check : Bool) : Asm :=
  let finish := fun i =>
    [i] ++ (if check then [whenCC (if t.signed then 0 else 2) (.fault k.definition 0)]
                       else []) ++ narrow t.bits
  match op with
  | .add => finish (sized t.bits 0x00 1 0)
  | .sub => finish (sized t.bits 0x28 1 0)
  | .neg => finish (sized t.bits 0xf6 3 0)
  | .mul => finish (sized t.bits 0xf6 (if t.signed then 5 else 4) 1)
  | .div => divide k t false
  | .rem => divide k t true
  | .shl => shiftBy k t true check
  | .shr => shiftBy k t false check

def comparison (t : Integer) (cc : Nat) : Asm :=
  [sized (if t.bits == 1 then 8 else t.bits) 0x38 1 0,
    modReg (0x190+cc) 0 0 [],modReg 0x1b6 0 0 []]

def binary (k : Site) (t : Integer) (tag : Nat) : Option Asm := do
  guard (scalar t.bits)
  if t.bits == 1 then guard (!t.signed && 9 ≤ tag && tag ≤ 26)
  match tag with
  | 5 => return arithmetic k t .add false
  | 6 => return arithmetic k t .sub false
  | 7 => return arithmetic k t .mul false
  | 9 => return [modReg 0x21 1 0]
  | 10 => return [modReg 0x09 1 0]
  | 11 => return [modReg 0x31 1 0]
  | 21 => return comparison t 4
  | 22 => return comparison t 5
  | 23 => return comparison t (if t.signed then 12 else 2)
  | 24 => return comparison t (if t.signed then 14 else 6)
  | 25 => return comparison t (if t.signed then 15 else 7)
  | 26 => return comparison t (if t.signed then 13 else 3)
  | 34 => return shiftBy k t true false
  | 35 => return shiftBy k t false false
  | _ => none

end Oath.X64.Structural
