import Oath.X64.Integer

/- Legacy SSE instructions are destructive. A VEX encoding either supplies
   an explicit first source (vvvv), or must have all four wire bits set.
   Scalar memory widths are independent of the XMM register width. -/
namespace Oath.X64.Fields
set_option backward.match.sparseCases false

private def unused (h : Header) := !h.vex || h.v == 0

private def sources (h : Header) (bits : Nat) (dest src : Operand) : List Operand :=
  if h.vex then [dest,.vec h.v bits,src] else [dest,src]

private def transfer (store : Bool) (reg rm : Operand) :=
  if store then [rm,reg] else [reg,rm]

private def scalar (f : Fields) : Option Operation := do
  let h := f.head
  let o := h.op
  let single := h.pp == 2
  let bits := if single then 32 else 64
  let intBits := if h.w then 64 else 32
  let r := f.vec 128
  let a := f.vrm bits
  guard (!h.long)
  if o == 0x10 || o == 0x11 then
    let name := if single then Mnemonic.movss else .movsd
    if f.modRM.hi == 3 then
      return ⟨name,if o == 0x10 then sources h 128 r a else sources h 128 a r⟩
    guard (unused h)
    return ⟨name,transfer (o == 0x11) r a⟩
  if o == 0x2a then
    return ⟨if single then .cvtsi2ss else .cvtsi2sd,sources h 128 r (f.rm intBits)⟩
  if o == 0x2c then
    guard (unused h)
    return ⟨if single then .cvttss2si else .cvttsd2si,[f.reg intBits,a]⟩
  let name ←
    if o == 0x58 then some (if single then Mnemonic.addss else .addsd)
    else if o == 0x59 then some (if single then .mulss else .mulsd)
    else if o == 0x5a then some (if single then .cvtss2sd else .cvtsd2ss)
    else if o == 0x5c then some (if single then .subss else .subsd)
    else if o == 0x5e then some (if single then .divss else .divsd)
    else none
  return ⟨name,sources h 128 r a⟩

private def packed (f : Fields) : Option Operation := do
  let h := f.head
  let o := h.op
  let dbl := h.pp == 1
  let bits := h.vectorWidth
  let r := f.vec bits
  let a := f.vrm bits
  if o == 0x2e || o == 0x2f then
    guard (unused h && !h.long)
    let name := if o == 0x2e then (if dbl then Mnemonic.ucomisd else .ucomiss)
                else (if dbl then .comisd else .comiss)
    return ⟨name,[r,f.vrm (if dbl then 64 else 32)]⟩
  if [0x10,0x11,0x28,0x29].contains o then
    guard (unused h)
    let name := if o < 0x28 then (if dbl then Mnemonic.movupd else .movups)
                else (if dbl then .movapd else .movaps)
    return ⟨name,transfer (o%2 == 1) r a⟩
  let args := sources h bits r a
  if o == 0x54 then return ⟨if dbl then .andpd else .andps,args⟩
  if o == 0x56 then return ⟨if dbl then .orpd else .orps,args⟩
  if o == 0x57 then return ⟨if dbl then .xorpd else .xorps,args⟩
  guard (!dbl)
  if o == 0xc2 || o == 0xc6 then
    guard (o != 0xc2 || f.imm < (if h.vex then 32 else 8))
    return ⟨if o == 0xc2 then .cmpps else .shufps,args ++ [f.literal]⟩
  guard (0x58 ≤ o && o ≤ 0x5f && o != 0x5a && o != 0x5b)
  let name ← select [.addps,.mulps,.subps,.minps,.divps,.maxps] (if o < 0x5a then o-0x58 else o-0x5a)
  return ⟨name,args⟩

private def vector (f : Fields) : Option Operation := do
  let h := f.head
  let o := h.op
  let p := h.pp
  let bits := h.vectorWidth
  let r := f.vec bits
  let a := f.vrm bits
  if o == 0x77 then
    guard (h.vex && p == 0 && h.v == 0)
    return ⟨if h.long then .zeroall else .zeroupper,[]⟩
  if o == 0x6f || o == 0x7f then
    guard (unused h && (p == 1 || p == 2))
    return ⟨if p == 1 then .movdqa else .movdqu,transfer (o == 0x7f) r a⟩
  if o == 0x6e || o == 0x7e || o == 0xd6 then
    guard (unused h && !h.long)
    if o == 0x7e && p == 2 then return ⟨.movq,[r,f.vrm 64]⟩
    guard (p == 1)
    if o == 0xd6 then return ⟨.movq,[f.vrm 64,r]⟩
    return ⟨if h.w then .movq else .movd,transfer (o == 0x7e) r (f.rm (if h.w then 64 else 32))⟩
  if o == 0xef && p == 1 then return ⟨.pxor,sources h bits r a⟩
  if o == 0x7c && p == 3 then return ⟨.haddps,sources h bits r a⟩
  if p ≥ 2 then f.scalar else f.packed

private def extendedVex (f : Fields) : Option Operation := do
  let h := f.head
  if h.op ≥ 0xf0 then return ← f.bmi
  guard (h.pp == 1 && !h.w)
  let bits := h.vectorWidth
  let r := f.vec bits
  let a := f.vrm bits
  if h.table == 2 then
    if h.op == 0x0c then return ⟨.permilps,sources h bits r a⟩
    guard (h.op == 0x18 && h.v == 0)
    return ⟨.broadcastss,[r,f.vrm 32]⟩
  if h.op == 0x4a then
    guard (f.imm%16 == 0)
    return ⟨.blendvps,sources h bits r a ++ [.vec (f.imm/16) bits]⟩
  guard (h.v == 0)
  if h.op == 4 then return ⟨.permilps,[r,a,f.literal]⟩
  guard (h.op == 0x19 && h.long && f.imm < 2)
  return ⟨.extractf128,[f.vrm 128,r,f.literal]⟩

private def classify (f : Fields) : Option Operation := do
  let h := f.head
  if h.primary then return ← f.integer
  if h.vex && h.table != 1 then return ← f.extendedVex
  if h.vex || [0x10,0x11,0x28,0x29,0x2a,0x2c,0x2e,0x2f,0x54,0x56,0x57,0x58,0x59,0x5a,
      0x5c,0x5d,0x5e,0x5f,0x6e,0x6f,0x7c,0x7e,0x7f,0xc2,0xc6,0xd6,0xef].contains h.op then
    return ← f.vector
  f.escaped

end Oath.X64.Fields

namespace Oath.X64
set_option backward.match.sparseCases false

def Mnemonic.control : Mnemonic → Bool
  | .jmp | .call | .jcc _ | .ret | .leave | .ud2 | .int3 | .push | .pop => true
  | _ => false

def Fields.interpret (f : Fields) : Option Operation :=
  f.classify.filter fun op => f.head.clean && (!op.name.control || f.head.pp == 0)

end Oath.X64
