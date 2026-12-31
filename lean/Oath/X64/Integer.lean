import Oath.X64.Inst

namespace Oath.X64.Fields
set_option backward.match.sparseCases false

def select : List Mnemonic → Nat → Option Mnemonic
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, n+1 => select xs n

private def alu (n : Nat) : Option Mnemonic :=
  select [.add,.or,.adc,.sbb,.and,.sub,.xor,.cmp] n

private def ordered (reverse : Bool) (x y : Operand) :=
  if reverse then [y,x] else [x,y]

private def group (f : Fields) : Option Operation := do
  let o := f.head.op
  let ext := f.modRM.mid
  let size := if [0x80,0xc0,0xc6,0xd0,0xd2,0xf6,0xfe].contains o then 8 else f.head.width
  let arg := f.rm size
  if o == 0xfe || o == 0xff then
    if ext ≤ 1 then return ⟨if ext == 0 then .inc else .dec,[arg]⟩
    guard (o == 0xff && [2,4,6].contains ext)
    return ⟨if ext == 2 then .call else if ext == 4 then .jmp else .push,[f.rm 64]⟩
  if o == 0xf6 || o == 0xf7 then
    if ext == 0 then return ⟨.test,[arg,f.literal]⟩
    guard (ext ≥ 2)
    let name ← select [.not,.neg,.mul,.imul,.div,.idiv] (ext-2)
    return ⟨name,[arg]⟩
  if [0x80,0x81,0x83].contains o then return ⟨← alu ext,[arg,f.literal]⟩
  if o == 0xc6 || o == 0xc7 then
    guard (ext == 0)
    return ⟨.mov,[arg,f.literal]⟩
  guard ([0xc0,0xc1,0xd0,0xd1,0xd2,0xd3].contains o && ext != 6)
  let count := if o < 0xd0 then f.literal else if o < 0xd2 then .imm 1 8 else .reg 1 8
  let name ← select [.rol,.ror,.rcl,.rcr,.shl,.shr,.shl,.sar] ext
  return ⟨name,[arg,count]⟩

def integer (f : Fields) : Option Operation := do
  let h := f.head
  let o := h.op
  let w := h.width
  guard (h.pp ≤ 1)
  if [0xc2,0xc3,0xc9,0xcc,0xe8,0xe9,0xeb].contains o || (0x70 ≤ o && o < 0x80) then
    if o == 0xc2 then return ⟨.ret,[f.literal]⟩
    if o == 0xc3 then return ⟨.ret,[]⟩
    if o == 0xc9 then return ⟨.leave,[]⟩
    if o == 0xcc then return ⟨.int3,[]⟩
    return ⟨if o < 0x80 then .jcc (o%16) else if o == 0xe8 then .call else .jmp,[f.relative]⟩
  let bits := if o%2 == 0 then 8 else w
  let shortReg := o%8 + 8*h.b
  if o < 0x40 && o%8 < 6 then
    let args := if o%8 < 4 then ordered (o%8 ≥ 2) (f.rm bits) (f.reg bits)
                else [.reg 0 bits,f.literal]
    return ⟨← alu (o/8),args⟩
  if 0x50 ≤ o && o < 0x60 then
    guard (h.pp == 0)
    return ⟨if o < 0x58 then .push else .pop,[.reg shortReg 64]⟩
  if o == 0x68 || o == 0x6a then
    guard (h.pp == 0)
    return ⟨.push,[f.literal]⟩
  if o == 0x8f then
    guard (h.pp == 0 && f.modRM.mid == 0)
    return ⟨.pop,[f.rm 64]⟩
  if o == 0x63 then
    guard h.w
    return ⟨.movsx,[f.reg 64,f.rm 32]⟩
  if o == 0x69 || o == 0x6b then return ⟨.imul,[f.reg w,f.rm w,f.literal]⟩
  if 0x84 ≤ o && o ≤ 0x8b then
    return ⟨if o < 0x86 then .test else if o < 0x88 then .xchg else .mov,
      ordered (o ≥ 0x8a) (f.rm bits) (f.reg bits)⟩
  if o == 0x8d then
    guard (f.modRM.hi != 3)
    return ⟨.lea,[f.reg w,f.rm w]⟩
  if 0x90 ≤ o && o ≤ 0x97 then
    if shortReg == 0 then return ⟨.nop,[]⟩
    return ⟨.xchg,[.reg 0 w,.reg shortReg w]⟩
  if o == 0x98 then return ⟨.extend,[.reg 0 w,.reg 0 (w/2)]⟩
  if o == 0x99 then return ⟨.extendPair,[.reg 2 w,.reg 0 w]⟩
  if o == 0xa8 || o == 0xa9 then return ⟨.test,[.reg 0 bits,f.literal]⟩
  if 0xb0 ≤ o && o < 0xc0 then return ⟨.mov,[f.gpr shortReg (if o < 0xb8 then 8 else w),f.literal]⟩
  f.group

def escaped (f : Fields) : Option Operation := do
  let h := f.head
  let w := h.width
  let o := h.op
  if o == 0x1e then
    guard (h.pp == 2 && h.rex == 0 && f.modRM.pack == 0xfa)
    return ⟨.endbr64,[]⟩
  if o == 0x1f then
    guard (f.modRM.mid == 0 && h.pp ≤ 1)
    return ⟨.nop,[]⟩
  if o == 0x0b then return ⟨.ud2,[]⟩
  if 0x80 ≤ o && o < 0x90 then
    return ⟨.jcc (o%16),[f.relative]⟩
  if 0x90 ≤ o && o < 0xa0 then
    guard (h.pp == 0 && f.modRM.mid == 0)
    return ⟨.setcc (o%16),[f.rm 8]⟩
  if h.pp == 2 && [0xb8,0xbc,0xbd].contains o then
    return ⟨if o == 0xb8 then .popcnt else if o == 0xbc then .tzcnt else .lzcnt,[f.reg w,f.rm w]⟩
  guard (h.pp ≤ 1)
  if 0x40 ≤ o && o < 0x50 then return ⟨.cmov (o%16),[f.reg w,f.rm w]⟩
  if o == 0xaf then return ⟨.imul,[f.reg w,f.rm w]⟩
  if o == 0xbc || o == 0xbd then return ⟨if o == 0xbc then .bsf else .bsr,[f.reg w,f.rm w]⟩
  if 0xc8 ≤ o && o ≤ 0xcf then
    guard (h.pp == 0)
    return ⟨.bswap,[.reg (o%8+8*h.b) w]⟩
  if [0xb6,0xb7,0xbe,0xbf].contains o then
    let src := if o%2 == 0 then 8 else 16
    guard (src < w)
    return ⟨if o < 0xbe then .movzx else .movsx,[f.reg w,f.rm src]⟩
  if [0xa4,0xa5,0xac,0xad].contains o then
    return ⟨if o < 0xac then .shld else .shrd,
      [f.rm w,f.reg w,if o%2 == 0 then f.literal else .reg 1 8]⟩
  guard ([0xa3,0xab,0xb3,0xbb,0xba].contains o)
  if o == 0xba then guard (f.modRM.mid ≥ 4)
  let sel := if o == 0xba then f.modRM.mid-4 else (o-0xa3)/8
  let name ← select [.bt,.bts,.btr,.btc] sel
  return ⟨name,[f.rm w,if o == 0xba then f.literal else f.reg w]⟩

-- BMI uses the VEX fields for integer operands, independently of SIMD.
def bmi (f : Fields) : Option Operation := do
  let h := f.head
  let w := if h.w then 64 else 32
  let p := h.pp
  let v := Operand.reg h.v w
  let r := f.reg w
  let a := f.rm w
  guard (!h.long)
  if h.table == 3 then
    guard (h.op == 0xf0 && p == 3 && h.v == 0)
    return ⟨.rorx,[r,a,f.literal]⟩
  if h.op == 0xf2 && p == 0 then return ⟨.andn,[r,v,a]⟩
  if h.op == 0xf3 && p == 0 then
    guard (f.modRM.mid != 0)
    let name ← select [.blsr,.blsmsk,.blsi] (f.modRM.mid-1)
    return ⟨name,[v,a]⟩
  if h.op == 0xf5 then
    if p == 0 then return ⟨.bzhi,[r,a,v]⟩
    guard (p ≥ 2)
    return ⟨if p == 2 then .pext else .pdep,[r,v,a]⟩
  if h.op == 0xf6 && p == 3 then return ⟨.mulx,[r,v,a]⟩
  guard (h.op == 0xf7)
  let name ← select [.bextr,.shlx,.sarx,.shrx] p
  return ⟨name,[r,a,v]⟩

end Oath.X64.Fields
