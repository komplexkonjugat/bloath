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

def File.base (s : File) (w : Nat) (y : Expr) (k : Nat) : Option Nat → Option Expr
  | none => some (Expr.binary .mul w y (.lit k))
  | some j => do pure (scaled w (← s.scalar w (.reg j w)) y k)

def File.lea (s : File) (d : Operand) (a : Address) : Option File := do
  if a.index.isNone then
    guard (d.width = 64)
    return ← s.write d (← s.pointer a)
  guard (a.rip = false ∧ a.offset = 0 ∧ d.width ≤ 64)
  let i ← a.index
  let y ← s.scalar d.width (.reg i d.width)
  let v ← s.base d.width y a.scale a.base
  s.write d (.word v)

def location : Operand → Bool
  | .reg .. | .mem .. => true
  | _ => false

def source (w : Nat) : Operand → Bool
  | .imm .. => true
  | a => location a && a.width == w

def operands (d a : Operand) :=
  location d && source d.width a && 0 < d.width && d.width ≤ 64

def File.compare (s : File) (test : Bool) (d a : Operand) : Option File := do
  guard (operands d a)
  let x ← s.read d.width d
  let y ← s.read d.width a
  if x = .stale ∧ y = .word (.lit 0) ∧ test = false then
    return {s with flags := .nonzero}
  let x ← File.bits x
  let y ← File.bits y
  if test then
    guard (x = y)
    return {s with flags := .zero d.width x}
  return {s with flags := .compare d.width x y}

def File.sum (s : File) (sub : Bool) (d a : Operand) : Option File := do
  guard (operands d a)
  let x ← s.scalar d.width d
  let y ← s.scalar d.width a
  let v := Expr.binary (if sub then .sub else .add) d.width x y
  File.write {s with flags := .sum d.width sub x y} d (.word v)

def File.adjustBy (s : File) (sub : Bool) (n w : Nat) : Option File := do
  let i := Word.signed w n
  File.adjust {s with flags := .unknown} (if sub then -i else i)

def File.addSub (s : File) (sub : Bool) (d a : Operand) : Option File :=
  match d,a with
  | .reg i k high,.imm n w =>
    if i = 4 ∧ k = 64 ∧ high = false then s.adjustBy sub n w else s.sum sub d a
  | _,_ => s.sum sub d a

def File.product (s : File) (signed : Bool) (d a b : Operand) : Option File := do
  guard (location a && a.width == d.width && operands d b)
  let x ← s.scalar d.width a
  let y ← s.scalar d.width b
  File.write {s with flags := .product d.width signed x y} d (.word (Expr.binary .mul d.width x y))

def File.multiply (s : File) (signed : Bool) (a : Operand) : Option File := do
  guard (location a = true ∧ (a.width = 32 ∨ a.width = 64))
  let d := Operand.reg 0 a.width
  let r ← s.product signed d d a
  return r.set 2 .unknown

def File.shift (s : File) (k : Op) (d : Operand) (raw : Nat) : Option File := do
  let b := shiftCount d.width raw
  guard (b > 0 ∧ location d = true ∧ 0 < d.width)
  let v ← s.read d.width d
  if k = .shl ∧ d.width = 64 ∧ v = .upper ∧ b = 32 then
    return ← File.write {s with flags := .unknown} d .shifted
  let x ← File.bits v
  let z := Expr.binary k d.width x (.lit b)
  File.write {s with flags := .zero d.width z} d (.word z)

def sameReg : Operand → Operand → Bool
  | .reg i w h,.reg j u g => decide (i = j ∧ w = u ∧ h = g ∧ i < 16)
  | _,_ => false

def File.logical (s : File) (k : Op) (d a : Operand) : Option File := do
  guard (operands d a)
  if k = .xor ∧ sameReg d a then
    return ← File.write {s with flags := .zero d.width (.lit 0)} d (.word (.lit 0))
  let x ← s.read d.width d
  let y ← s.read d.width a
  if k = .bor ∧ d.width = 64 ∧ x = .shifted ∧ y = .depth then
    return ← File.write {s with flags := .unknown} d .restored
  let x ← File.bits x
  let y ← File.bits y
  let z := if k = .band then mask d.width x y else Expr.binary k d.width x y
  File.write {s with flags := .zero d.width z} d (.word z)

def vectorIndex : Operand → Option GP
  | .vec i _ => if h : i < 16 then some ⟨i,h⟩ else none
  | _ => none

def File.setLane (s : File) (i : GP) (w : Nat) (x : Expr) :=
  {s with xmm := fun j => if i.val == j then .input x w else s.xmm j}

def File.lane (s : File) (d : Operand) (w : Nat) (x : Expr) : Option File := do
  if let .vec .. := d then return s.setLane (← vectorIndex d) w x
  guard (d.width = w)
  s.write d (.word x)

def vectorWidth (w : Nat) : Operand → Bool
  | .vec _ v => decide (w ≤ v)
  | a => location a && a.width == w

def File.readFP (s : File) (w : Nat) (a : Operand) : Option Expr := do
  guard (vectorWidth w a)
  s.scalar w a

def File.fp (s : File) (f : FP) (k : Nat) (d a b : Operand) : Option File := do
  let i ← vectorIndex d
  let x ← s.readFP f.width a
  let y ← s.readFP f.width b
  return {s.setLane i f.width (.fp f k s.serial x y) with serial := s.serial+1}

def File.transport (s : File) (w : Nat) (d a : Operand) : Option File := do
  s.lane d w (← s.readFP w a)

def File.moveScalar (s : File) (w : Nat) (d a b : Operand) : Option File := do
  match d with
  | .mem .. => s.transport w d b
  | .vec .. =>
    unless b matches .mem .. do
      let _ ← vectorIndex a
    s.transport w d b
  | _ => none

def File.fpOp (s : File) (op : Mnemonic) (d a b : Operand) : Option File :=
  match op with
  | .movss => s.moveScalar 32 d a b
  | .movsd => s.moveScalar 64 d a b
  | .addss => s.fp .f32 16 d a b
  | .addsd => s.fp .f64 16 d a b
  | .subss => s.fp .f32 17 d a b
  | .subsd => s.fp .f64 17 d a b
  | .mulss => s.fp .f32 18 d a b
  | .mulsd => s.fp .f64 18 d a b
  | .divss => s.fp .f32 19 d a b
  | .divsd => s.fp .f64 19 d a b
  | _ => none

def File.copy (s : File) (extend : Bool) (d a : Operand) : Option File := do
  guard (if extend then location a = true ∧ a.width ≤ d.width else source d.width a = true)
  s.write d (← s.read d.width a)

def File.pair (s : File) (op : Mnemonic) (d a : Operand) : Option File := do
  match op with
  | .mov => s.copy false d a
  | .movzx => s.copy true d a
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
  | .shr | .shl | .sar =>
    let .imm x _ := a | none
    s.shift (match op with | .shr => .shr | .shl => .shl | _ => .sar) d x
  | .movd => s.transport 32 d a
  | .movq => s.transport 64 d a
  | _ => s.fpOp op d d a

def File.single (s : File) (op : Mnemonic) (a : Operand) : Option File :=
  match op with
  | .push | .pop => do
    let .reg i w h := a | none
    guard (i < 16 ∧ w = 64 ∧ h = false)
    if op matches .push then s.push i else s.pop i
  | .mul => s.multiply false a
  | .imul => s.multiply true a
  | _ => none

def File.compute (s : File) (op : Mnemonic) : List Operand → Option File
  | [] => match op with | .nop | .endbr64 => some s | _ => none
  | [a] => s.single op a
  | [d,a] => s.pair op d a
  | [d,a,b] => match op with | .imul => s.product true d a b | _ => s.fpOp op d a b
  | _ => none

def File.untaken (s : File) (d : Operand) : Option File := do
  if d.width = 32 then s.write d (← s.read d.width d) else pure s

def File.cmov (s : File) (cc : Nat) (d a : Operand) : Option Transfer := do
  guard (location d = true ∧ location a = true ∧ a.width = d.width)
  let y ← s.write d (← s.read d.width a)
  let n ← s.untaken d
  branch s.flags cc y n

end Oath.X64.LLVM.Target
