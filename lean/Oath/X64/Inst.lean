import Oath.X64.Encode

/- Lossless syntax and the operand view. The syntax distinguishes alternate
   machine encodings of the same operation (including immediate sizes,
   displacement sizes, direction bits and the two VEX forms). -/
namespace Oath.X64
set_option backward.match.sparseCases false

structure Header where
  prefixes : Octets
  lead : UInt8
  vexBits : Nat
  extended : Nat

namespace Header

def codec : Codec Header :=
  (Codec.leader.seq fun p =>
    let b := p.2.toNat
    (Codec.word (if b == 0xc4 then 2 else if b == 0xc5 then 1 else 0)).seq fun _ =>
      Codec.word (if [0x0f,0xc4,0xc5].contains b then 1 else 0)).parts
    (fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩)
    (fun h => ((h.prefixes,h.lead),h.vexBits,h.extended)) (fun _ => rfl)

def vex (h : Header) := h.lead.toNat == 0xc4 || h.lead.toNat == 0xc5
def primary (h : Header) := !h.vex && h.lead.toNat != 0x0f
def op (h : Header) := if h.primary then h.lead.toNat else h.extended
def table (h : Header) :=
  if h.primary then 0 else if h.lead.toNat == 0xc4 then h.vexBits%32 else 1

def rexByte (x : UInt8) := 0x40 ≤ x.toNat && x.toNat < 0x50
def rex (h : Header) : Nat :=
  match h.prefixes.find? rexByte with
  | some b => b.toNat
  | none => 0

-- R/X/B and vvvv are complemented on the wire. VEX2 implies X=B=W=0.
def flagByte (h : Header) := if h.lead.toNat == 0xc4 then h.vexBits/256 else h.vexBits
def r (h : Header) := if h.vex then 1-h.vexBits/128%2 else h.rex/4%2
def x (h : Header) := if h.lead.toNat == 0xc4 then 1-h.vexBits/64%2 else h.rex/2%2
def b (h : Header) := if h.lead.toNat == 0xc4 then 1-h.vexBits/32%2 else h.rex%2
def w (h : Header) : Bool := if h.lead.toNat == 0xc4 then h.flagByte ≥ 128 else h.rex ≥ 0x48
def v (h : Header) := 15-h.flagByte/8%16
def long (h : Header) := h.flagByte/4%2 == 1
def vectorWidth (h : Header) := if h.long then 256 else 128

-- Use VEX.pp numbering for both forms.
def pp (h : Header) : Nat :=
  if h.vex then h.flagByte%4 else
  match h.prefixes with
  | [] => 0
  | a::_ => if a.toNat == 0x66 then 1 else if a.toNat == 0xf3 then 2
            else if a.toNat == 0xf2 then 3 else 0

def padding (h : Header) :=
  !h.vex && h.table == 1 && h.op == 0x1f &&
    match h.prefixes.reverse with
    | [] => true
    | last::ps => [0x66,0x2e].contains last.toNat && ps.all (fun a => a.toNat == 0x66)

def clean (h : Header) : Bool :=
  if h.vex then h.prefixes.isEmpty && [1,2,3].contains h.table
  else h.padding ||
    match h.prefixes with
    | [] => true
    | [a] => rexByte a || h.pp != 0
    | [_,b] => h.pp != 0 && rexByte b
    | _ => false

def width (h : Header) := if h.w then 64 else if h.pp == 1 then 16 else 32

def modRM (h : Header) : Bool :=
  let o := h.op
  if h.vex then !(h.table == 1 && o == 0x77)
  else if !h.primary then
    o != 0x0b && !(0x80 ≤ o && o < 0x90) && !(0xc8 ≤ o && o ≤ 0xcf)
  else (o < 0x40 && o%8 < 4) || (0x80 ≤ o && o ≤ 0x8f) ||
    [0x63,0x69,0x6b,0xc0,0xc1,0xc6,0xc7,0xd0,0xd1,0xd2,0xd3,0xf6,0xf7,0xfe,0xff].contains o

def immBytes (h : Header) (m : Bits) : Nat :=
  let o := h.op
  if h.table == 3 then 1
  else if h.table == 2 then 0
  else if !h.primary then
    if 0x80 ≤ o && o < 0x90 then 4
    else if [0x70,0xa4,0xac,0xba,0xc2,0xc6].contains o then 1 else 0
  else if (0x70 ≤ o && o < 0x80) || (0xb0 ≤ o && o < 0xb8) || (o < 64 && o%8 == 4) ||
      [0x6a,0x6b,0x80,0x83,0xa8,0xc0,0xc1,0xc6,0xeb].contains o ||
      (o == 0xf6 && m.mid == 0) then 1
  else if o == 0xe8 || o == 0xe9 then 4
  else if o == 0xc2 then 2
  else if 0xb8 ≤ o && o < 0xc0 then h.width/8
  else if (o < 64 && o%8 == 5) || [0x68,0x69,0x81,0xa9,0xc7].contains o ||
      (o == 0xf7 && m.mid == 0) then if h.width == 16 then 2 else 4
  else 0

end Header

def Bits.hasSib (m : Bits) := m.hi != 3 && m.lo == 4
def Bits.rip (m : Bits) := m.hi == 0 && m.lo == 5
def Bits.dispBytes (m sib : Bits) : Nat :=
  if m.hi == 1 then 1
  else if m.hi == 2 || m.rip || (m.hi == 0 && m.hasSib && sib.lo == 5) then 4
  else 0

structure Fields where
  head : Header
  modRM : Bits
  sib : Bits
  disp : Nat
  imm : Nat

def Fields.codec : Codec Fields :=
  (Header.codec.seq fun h =>
    (Bits.codec h.modRM).seq fun m =>
      (Bits.codec m.hasSib).seq fun s =>
        (Codec.word (m.dispBytes s)).seq fun _ => Codec.word (h.immBytes m)).parts
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩)
    (fun f => (f.head,f.modRM,f.sib,f.disp,f.imm)) (fun _ => rfl)

inductive Mnemonic where
  | mov | movsx | movzx | lea | xchg | nop | endbr64 | int3 | ud2
  | push | pop | leave | ret | call | jmp | jcc (cc : Nat) | cmov (cc : Nat) | setcc (cc : Nat)
  | add | adc | sub | sbb | cmp | neg | inc | dec | mul | imul | div | idiv | extend | extendPair
  | and | or | xor | not | test | bt | bts | btr | btc | rol | ror | rcl | rcr | shl | shr | sar
  | shld | shrd | bswap | bsf | bsr | popcnt | lzcnt | tzcnt
  | andn | bextr | blsi | blsmsk | blsr | bzhi | mulx | pext | pdep | shrx | shlx | sarx | rorx
  | movss | movsd | addss | addsd | subss | subsd | mulss | mulsd | divss | divsd
  | ucomiss | ucomisd | comiss | comisd | cvttss2si | cvttsd2si | cvtsi2ss | cvtsi2sd
  | cvtss2sd | cvtsd2ss | xorps | xorpd | andps | andpd | orps | orpd
  | movd | movq | movdqa | movdqu | pxor | movups | movaps | movupd | movapd
  | addps | subps | mulps | divps | maxps | minps | cmpps | blendvps | haddps | shufps
  | permilps | extractf128 | broadcastss | zeroupper | zeroall

structure Address where
  rip : Bool
  base : Option Nat
  index : Option Nat
  scale : Nat
  offset : Int

-- Intel order. Widths are in bits. Immediate and relative fields retain
-- their encoded widths; e.g. ADD r64,imm8 does not have a 64-bit literal.
inductive Operand where
  | reg (index width : Nat) (high : Bool := false)
  | vec (index width : Nat)
  | mem (addr : Address) (width : Nat)
  | imm (raw width : Nat)
  | rel (raw width : Nat)

structure Operation where
  name : Mnemonic
  operands : List Operand

namespace Fields

def address (f : Fields) : Address :=
  let m := f.modRM
  let s := f.sib
  let base := if m.hasSib then s.lo else m.lo
  let idx := s.mid + 8*f.head.x
  let modulus := 256^(m.dispBytes s)
  let offset := if f.disp < modulus/2 then (f.disp : Int)
                else (f.disp : Int) - modulus
  ⟨m.rip,if m.hi == 0 && base == 5 then none else some (base+8*f.head.b),
    if m.hasSib && idx != 4 then some idx else none,2^s.hi,
    if m.dispBytes s == 0 then 0 else offset⟩

def gpr (f : Fields) (n bits : Nat) : Operand :=
  if bits == 8 && f.head.rex == 0 && 4 ≤ n && n < 8 then .reg (n-4) bits true
  else .reg n bits

def regIndex (f : Fields) := f.modRM.mid + 8*f.head.r
def reg (f : Fields) (width : Nat) := f.gpr f.regIndex width
def rm (f : Fields) (width : Nat) : Operand :=
  if f.modRM.hi == 3 then f.gpr (f.modRM.lo + 8*f.head.b) width
  else .mem f.address width

def vec (f : Fields) (bits := 128) : Operand := .vec f.regIndex bits
def vrm (f : Fields) (bits : Nat) : Operand :=
  if f.modRM.hi == 3 then .vec (f.modRM.lo + 8*f.head.b) (max 128 bits)
  else .mem f.address bits

def literal (f : Fields) := Operand.imm f.imm (8*f.head.immBytes f.modRM)
def relative (f : Fields) := Operand.rel f.imm (8*f.head.immBytes f.modRM)

end Fields
end Oath.X64
