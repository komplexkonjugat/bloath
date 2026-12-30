import Oath.X64.LLVM.Frame
import Oath.X64.LLVM.Masks

/- Keep the producer of a flag, including the operand size and the
   interpretation of MUL versus IMUL. The low bit of a condition code
   exchanges its successors. CMOV splits the state after reading both
   operands so neither an invalid read nor a write to EAX is lost. -/
namespace Oath.X64.LLVM.Target
open Oath.BIR.Generic (FP Arithmetic)
set_option backward.match.sparseCases false

def Status.predicate (cc : Nat) : Status → Option Expr
  | .unknown => none
  | .nonzero => if cc = 2 then some (.lit 0) else none
  | .zero w x => if cc = 2 then some (Expr.binary .eq w x (.lit 0)) else none
  | .product w signed x y =>
    if cc = 0 ∨ cc = 1 then some (Expr.overflow ⟨w,signed⟩ .mul x y) else none
  | .sum w sub x y =>
    if cc = 0 ∨ cc = 1 then
      some (Expr.overflow ⟨w,cc == 0⟩ (if sub then .sub else .add) x y)
    else none
  | .compare w x y => do
    let op ← match cc with
      | 1 => some (Op.lt false)
      | 2 => some .eq
      | 3 => some (.le false)
      | 6 => some (.lt true)
      | 7 => some (.le true)
      | _ => none
    return Expr.binary op w x y

inductive Transfer where
  | go (next : File)
  | test (c : Expr) (yes no : File)

def Transfer.move : Transfer → Move File
  | .go s => .go (.run s)
  | .test c y n => .branch c (.run y) (.run n)

def branch (f : Status) (cc : Nat) (y n : File) : Option Transfer := do
  let c ← f.predicate (cc/2)
  return if cc%2 = 0 then .test c y n else .test c n y

def scaled (w : Nat) (x y : Expr) (scale : Nat) :=
  if x = y then Expr.binary .mul w x (.lit (scale+1))
  else Expr.binary .add w x (Expr.binary .mul w y (.lit scale))

theorem scaled_value (ρ : Inputs) :
    (scaled w x y k).eval ρ = (x.eval ρ + y.eval ρ*k)%2^w := by
  unfold scaled
  split
  · next eq => rw [eq,Expr.binary_eval,Op.run,Expr.eval,Nat.mul_succ,Nat.add_comm]
  · rw [Expr.binary_eval,Expr.binary_eval,Op.run,Op.run,Expr.eval,Nat.add_mod_mod]

def File.lea (s : File) (d : Operand) (a : Address) : Option File := do
  if a.index.isNone then return ← s.write d (← s.pointer a)
  guard (!a.rip && decide (a.offset = 0))
  let i ← a.index
  let y ← s.scalar d.width (.reg i d.width)
  let v ← match a.base with
    | none => some (Expr.binary .mul d.width y (.lit a.scale))
    | some j => do pure (scaled d.width (← s.scalar d.width (.reg j d.width)) y a.scale)
  s.write d (.word v)

def File.compare (s : File) (test : Bool) (d a : Operand) : Option File := do
  let x ← s.read d.width d
  let y ← s.read d.width a
  if x = .stale ∧ y = .word (.lit 0) ∧ test = false then
    return {s with flags := .nonzero}
  let .word x := x | none
  let .word y := y | none
  if test then
    guard (x = y)
    return {s with flags := .zero d.width x}
  return {s with flags := .compare d.width x y}

def File.addSub (s : File) (sub : Bool) (d a : Operand) : Option File := do
  if let .reg 4 64 false := d then
    let .imm n w := a | none
    let i := Word.signed w n
    let r ← s.adjust (if sub then -i else i)
    return {r with flags := .unknown}
  let x ← s.scalar d.width d
  let y ← s.scalar d.width a
  let v := Expr.binary (if sub then .sub else .add) d.width x y
  let r ← s.write d (.word v)
  return {r with flags := .sum d.width sub x y}

def File.product (s : File) (signed : Bool) (d a b : Operand) : Option File := do
  let x ← s.scalar d.width a
  let y ← s.scalar d.width b
  let r ← s.write d (.word (Expr.binary .mul d.width x y))
  return {r with flags := .product d.width signed x y}

def File.multiply (s : File) (signed : Bool) (a : Operand) : Option File := do
  guard (a.width = 32 ∨ a.width = 64)
  let d := Operand.reg 0 a.width
  let r ← s.product signed d d a
  return r.set 2 .unknown

def File.shift (s : File) (k : Op) (d a : Operand) : Option File := do
  let .imm raw _ := a | none
  let b := raw % (if d.width = 64 then 64 else 32)
  guard (b > 0)
  let v ← s.read d.width d
  if k = .shl ∧ d.width = 64 ∧ v = .upper ∧ b = 32 then
    return {← s.write d .shifted with flags := .unknown}
  let .word x := v | none
  let z := Expr.binary k d.width x (.lit b)
  return {← s.write d (.word z) with flags := .zero d.width z}

def sameReg : Operand → Operand → Bool
  | .reg i w h,.reg j u g => i == j && w == u && h == g
  | _,_ => false

def File.logical (s : File) (k : Op) (d a : Operand) : Option File := do
  if k = .xor ∧ sameReg d a then
    return {← s.write d (.word (.lit 0)) with flags := .zero d.width (.lit 0)}
  let x ← s.read d.width d
  let y ← s.read d.width a
  if k = .bor ∧ d.width = 64 ∧ x = .shifted ∧ y = .depth then
    return {← s.write d .restored with flags := .unknown}
  let .word x := x | none
  let .word y := y | none
  let z := if k = .band then mask d.width x y else Expr.binary k d.width x y
  return {← s.write d (.word z) with flags := .zero d.width z}

def File.lane (s : File) (d : Operand) (w : Nat) (x : Expr) : Option File :=
  match d with
  | .vec i _ => some {s with xmm := fun j => if i == j then .input x w else s.xmm j}
  | _ => s.write d (.word x)

def File.fp (s : File) (f : FP) (k : Nat) (d a b : Operand) : Option File := do
  let x ← s.scalar f.width a
  let y ← s.scalar f.width b
  let r ← s.lane d f.width (.fp f k s.serial x y)
  return {r with serial := s.serial+1}

def File.transport (s : File) (w : Nat) (d a : Operand) : Option File := do
  s.lane d w (← s.scalar w a)

def File.fpOp (s : File) (op : Mnemonic) (d a b : Operand) : Option File :=
  match op with
  | .movss => s.transport 32 d b
  | .movsd => s.transport 64 d b
  | .addss => s.fp .f32 16 d a b
  | .addsd => s.fp .f64 16 d a b
  | .subss => s.fp .f32 17 d a b
  | .subsd => s.fp .f64 17 d a b
  | .mulss => s.fp .f32 18 d a b
  | .mulsd => s.fp .f64 18 d a b
  | .divss => s.fp .f32 19 d a b
  | .divsd => s.fp .f64 19 d a b
  | _ => none

def File.pair (s : File) (op : Mnemonic) (d a : Operand) : Option File := do
  match op with
  | .mov | .movzx => s.write d (← s.read d.width a)
  | .lea =>
    let .mem addr _ := a | none
    s.lea d addr
  | .cmp => s.compare false d a
  | .test => s.compare true d a
  | .add => s.addSub false d a
  | .sub => s.addSub true d a
  | .imul => s.product true d d a
  | .xor => s.logical .xor d a
  | .and => s.logical .band d a
  | .or => s.logical .bor d a
  | .shr => s.shift .shr d a
  | .shl => s.shift .shl d a
  | .sar => s.shift .sar d a
  | .movd => s.transport 32 d a
  | .movq => s.transport 64 d a
  | _ => s.fpOp op d d a

def File.compute (s : File) (op : Mnemonic) (os : List Operand) : Option File :=
  match op,os with
  | .nop,_ | .endbr64,[] => some s
  | .push,[.reg i 64 false] => s.push i
  | .pop,[.reg i 64 false] => s.pop i
  | .mul,[a] => s.multiply false a
  | .imul,[a] => s.multiply true a
  | .imul,[d,a,b] => s.product true d a b
  | _,[d,a] => s.pair op d a
  | _,[d,a,b] => s.fpOp op d a b
  | _,_ => none

def File.cmov (s : File) (cc : Nat) (d a : Operand) : Option Transfer := do
  let y ← s.write d (← s.read d.width a)
  let n ← if d.width = 32 then s.write d (← s.read d.width d) else pure s
  branch s.flags cc y n

end Oath.X64.LLVM.Target
