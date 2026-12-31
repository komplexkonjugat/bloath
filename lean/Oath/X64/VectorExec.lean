import Oath.X64.Lanes

namespace Oath.X64.Machine
open Oath.BIR.Generic (FP)
set_option backward.match.sparseCases false

-- Operands are evaluated before any destination write. For legacy
-- destructive operations the first source is the old destination.
private def sources (d : Operand) : List Operand → Effect (Operand × Operand)
  | [b] => .ok (d,b)
  | [a,b] => .ok (a,b)
  | _ => .error .unsupported

private def moveScalar (s : Machine) (vex : Bool) (w : Nat) (d : Operand)
    (args : List Operand) : Effect Plan := do
  let (a,b) ← sources d args
  let lo := Lane.copy w (← s.read b)
  if d matches .mem .. then return .exact (← s.write vex d lo)
  -- A scalar memory load clears the other XMM lanes. The register
  -- form uses the first source, which can differ from d under VEX.
  let keep ← if b matches .mem .. then pure 0 else s.read a
  return .exact (← s.write vex d (Ymm.merge w keep lo))

private def move (s : Machine) (vex : Bool) (op : Mnemonic) (d src : Operand) : Effect Plan := do
  let aligned := op matches .movdqa | .movaps | .movapd
  let x ← s.read src aligned
  let z := match op with
    | .movd => Lane.copy 32 x
    | .movq => Lane.copy 64 x
    | _ => x
  return .exact (← s.write vex d z aligned)

private def compare (s : Machine) (op : Mnemonic) (a b : Operand) : Effect Plan := do
  let f := if op matches .comiss | .ucomiss then FP.f32 else FP.f64
  let x := Lane.copy f.width (← s.read a)
  let y := Lane.copy f.width (← s.read b)
  let flags := SSE.compareFlags f x y
  let next := s.raise (SSE.compareStatus f (op matches .comiss | .comisd) x y)
  return .exact {next with core := {s.core with flags}}

private def cvtt (s : Machine) (f : FP) (d src : Operand) : Effect Plan := do
  let z := SSE.trunc f d.width (Lane.copy f.width (← s.read src))
  return .exact {(s.raise z.status) with core := ← s.core.write d z.value}

private def tag : Mnemonic → Nat
  | .addss | .addsd | .addps => 16
  | .subss | .subsd | .subps => 17
  | .mulss | .mulsd | .mulps => 18
  | _ => 19

private def scalar (s : Machine) (vex : Bool) (op : Mnemonic) (d : Operand)
    (args : List Operand) : Effect Plan := do
  let .vec n _ := d | throw .unsupported
  let (a,b) ← sources d args
  let keep ← s.read a
  let raw ← s.read b
  let f := if op matches .addss | .subss | .mulss | .divss | .cvtsi2ss | .cvtsd2ss
           then FP.f32 else FP.f64
  let z := match op with
    | .cvtsi2ss | .cvtsi2sd => SSE.fromInt f (Word.signed b.width raw)
    | .cvtss2sd => SSE.convert .f32 .f64 (Lane.copy 32 raw)
    | .cvtsd2ss => SSE.convert .f64 .f32 (Lane.copy 64 raw)
    | _ => SSE.arithmetic f (tag op) (Lane.copy f.width keep) (Lane.copy f.width raw)
  return .produce ⟨s.raise z.status,← State.index n,vex,128,f,true,keep,z.value⟩

private def packed (s : Machine) (vex : Bool) (op : Mnemonic) (d : Operand)
    (args : List Operand) : Effect Plan := do
  let .vec n w := d | throw .unsupported
  let (a,b) ← sources d args
  let x ← s.read a
  let y ← s.read b (!vex)
  let f := if op matches .andpd | .orpd | .xorpd then FP.f64 else FP.f32
  let arithmetic := op matches .addps | .subps | .mulps | .divps | .haddps
  let z := Lane.pack f.width (fun i =>
    let l := laneBits f.width x i
    let r := laneBits f.width y i
    match op with
    | .haddps => Lane.horizontal x y i
    | .maxps | .minps => SSE.minmax f (op matches .maxps) l r
    | .addps | .subps | .mulps | .divps => SSE.arithmetic f (tag op) l r
    | _ => ⟨Lane.logical op f l r,0⟩) (w/f.width)
  let next := s.raise z.status
  if arithmetic then return .produce ⟨next,← State.index n,vex,w,f,false,0,z.value⟩
  return .exact (← next.write vex d z.value)

private def rearrange (s : Machine) (vex : Bool) (op : Mnemonic) (d : Operand)
    (args : List Operand) : Effect Plan := do
  let w := d.width
  let lanes : Nat → Lane ← match op,args with
    | .broadcastss,[a] => do
      let x ← s.read a
      pure fun _ => Lane.mk (Lane.copy 32 x) 0
    | .permilps,[a,b] => do
      let x ← s.read a
      let y ← s.read b
      pure (Lane.permute x y (b matches .imm ..))
    | .blendvps,[a,b,mask] => do
      let x ← s.read a
      let y ← s.read b
      let m ← s.read mask
      pure fun i => Lane.mk (Lane.select (laneBits 32 x i) (laneBits 32 y i) (laneBits 32 m i)) 0
    | _,_ => do
      let (a,b,imm) ← match args with
        | [b,.imm k _] => pure (d,b,k)
        | [a,b,.imm k _] => pure (a,b,k)
        | _ => throw .unsupported
      let x ← s.read a
      let y ← s.read b (!vex)
      if op matches .shufps then pure (Lane.shuffle x y imm)
      else pure fun i => SSE.compareLane imm (laneBits 32 x i) (laneBits 32 y i)
  let z := Lane.pack 32 lanes (w/32)
  return .exact (← (s.raise z.status).write vex d z.value)

-- Called with the fall-through PC, just like the integer dispatcher.
def vector (s : Machine) (vex : Bool) (op : Mnemonic) (args : List Operand) : Effect Plan := do
  match op,args with
  | .zeroupper,[] => return .exact (s.clear false)
  | .zeroall,[] => return .exact (s.clear true)
  | .movss,d::rest => s.moveScalar vex 32 d rest
  | .movsd,d::rest => s.moveScalar vex 64 d rest
  | .cvttss2si,[d,b] => s.cvtt .f32 d b
  | .cvttsd2si,[d,b] => s.cvtt .f64 d b
  | .extractf128,[d,a,.imm k _] =>
    let v := laneBits 128 (← s.read a) k
    return .exact (← s.write vex d v)
  | _,d::rest =>
    match op with
    | .movd | .movq | .movdqa | .movdqu | .movups | .movupd | .movaps | .movapd =>
      let [a] := rest | throw .unsupported
      s.move vex op d a
    | .ucomiss | .ucomisd | .comiss | .comisd =>
      let [a] := rest | throw .unsupported
      s.compare op d a
    | .addss | .addsd | .subss | .subsd | .mulss | .mulsd | .divss | .divsd
    | .cvtsi2ss | .cvtsi2sd | .cvtss2sd | .cvtsd2ss => s.scalar vex op d rest
    | .xorps | .xorpd | .andps | .andpd | .orps | .orpd | .pxor
    | .addps | .subps | .mulps | .divps | .maxps | .minps | .haddps => s.packed vex op d rest
    | .blendvps | .shufps | .cmpps | .permilps | .broadcastss => s.rearrange vex op d rest
    | _ => throw .unsupported
  | _,_ => throw .unsupported

end Oath.X64.Machine
