import Oath.X64.Alu
import Oath.X64.BitOps
import Oath.X64.VectorExec

namespace Oath.X64.State
set_option backward.match.sparseCases false
open Word

def push (s : State) (v : Nat) : Effect State := do
  let sp := wrap 64 ((← s.gp GP.rsp : Nat) - (8 : Int))
  (s.put GP.rsp sp).store sp 64 v

def pop (s : State) (d : Operand) : Effect State := do
  let sp ← s.gp GP.rsp
  let v ← s.load sp 64
  -- POP addresses its destination after the implicit increment.
  (s.put GP.rsp (sp+8)).write d v

def ret (s : State) (extra : Nat) : Effect State := do
  let sp ← s.gp GP.rsp
  let dest ← s.load sp 64
  return {s.put GP.rsp (sp+8+extra) with pc := dest}

def target (s : State) : Operand → Effect Nat
  | .rel x w => pure (wrap 64 (s.pc + signed w x))
  | a => s.read a

def single (s : State) (op : Mnemonic) (a : Operand) : Effect State := do
  match op with
  | .push => s.push (← s.source 64 a)
  | .pop => s.pop a
  | .ret => s.ret (← s.read a)
  | .jmp => return {s with pc := ← s.target a}
  | .jcc cc =>
    if ← s.condition cc then return {s with pc := ← s.target a}
    return s
  | .call =>
    let dest ← s.target a
    return {← s.push s.pc with pc := dest}
  | .setcc cc => s.write a (← s.condition cc).toNat
  | .inc | .dec | .neg | .not => s.unary op a
  | .mul | .imul => s.multiply (op matches .imul) a
  | .div | .idiv => s.divide (op matches .idiv) a
  | .bswap => s.write a (reverseBytes (a.width/8) (← s.read a))
  | _ => throw .unsupported

def pair (s : State) (op : Mnemonic) (d a : Operand) : Effect State := do
  match op with
  | .mov => s.write d (← s.source d.width a)
  | .movzx => s.write d (← s.read a)
  | .extend | .movsx => s.write d (sext a.width d.width (← s.read a))
  | .extendPair => s.write d (if sign a.width (← s.read a) then mask d.width else 0)
  | .lea =>
    let .mem addr _ := a | throw .unsupported
    s.write d (← s.address addr)
  | .cmov cc =>
    -- Even an untaken CMOV reads the source, and a 32-bit destination
    -- clears its high half on either path.
    let v ← s.read a
    if ← s.condition cc then return ← s.write d v
    if d.width == 32 then return ← s.write d (← s.read d)
    return s
  | .xchg =>
    let old ← s.read d
    let v ← s.read a
    -- The decoder places a memory operand first. Resolve it before
    -- overwriting any base or index register.
    (← s.write d v).write a old
  | .add | .adc | .sub | .sbb | .cmp => s.binary op d a
  | .or | .xor | .and | .test => s.logical op d a
  | .imul => s.imul d d a
  | .bt | .bts | .btr | .btc => s.bitOp op d a
  | .bsf | .bsr | .lzcnt | .tzcnt | .popcnt => s.scan op d a
  | .blsi | .blsr | .blsmsk => s.lowest op d a
  | .shl | .shr | .sar | .rol | .ror | .rcl | .rcr => s.shiftOp op d a
  | _ => throw .unsupported

-- Only exec receives an instruction. These dispatchers operate on its
-- already checked operand view, with pc advanced past the encoding.
def dispatch (s : State) (op : Mnemonic) : List Operand → Effect State
  | [] => do
    match op with
    | .nop | .endbr64 => return s
    | .ud2 => throw .ud
    | .int3 => throw .breakpoint
    | .ret => s.ret 0
    | .leave => (s.put GP.rsp (← s.gp GP.rbp)).pop (.reg 5 64)
    | _ => throw .unsupported
  | [a] => s.single op a
  | [d,a] => s.pair op d a
  | [d,a,b] =>
    match op with
    | .imul => s.imul d a b
    | .shld | .shrd => s.doubleShift (op matches .shld) d a b
    | .mulx => s.mulx d a b
    | .andn | .bextr | .bzhi | .pdep | .pext | .rorx | .shlx | .shrx | .sarx => s.bmi op d a b
    | _ => .error .unsupported
  | _ => .error .unsupported

def exec (s : State) (i : Inst) : Effect State :=
  if s.pc+i.length < 2^64 then
    dispatch {s with pc := s.pc+i.length} i.operation.name i.operation.operands
  else .error .address

end Oath.X64.State

namespace Oath.X64.Machine
set_option backward.match.sparseCases false

-- Lift a completed integer transition unchanged. Only the integer
-- dispatcher's unsupported case delegates to the vector operand view.
def exec (s : Machine) (i : Inst) : Effect Plan :=
  match s.core.exec i with
  | .ok core => .ok (.exact {s with core})
  | .error .unsupported =>
    let next := {s with core := {s.core with pc := s.core.pc+i.length}}
    next.vector i.fields.head.vex i.operation.name i.operation.operands
  | .error e => .error e

-- The original operand view has packed MINPS/MAXPS only. Use its same
-- lossless field codec for the scalar F2 0F 5D/5F (MINSD/MAXSD) forms.
def readSD (xs : Octets) : Option Fields := do
  let (f,_) ← Fields.codec.read xs
  let h := f.head
  let n := (Fields.codec.write f).length
  guard (h.clean && h.table == 1 && h.pp == 3 && !h.long &&
    (h.op == 0x5d || h.op == 0x5f) && 1 ≤ n && n ≤ 15)
  return f

def execSD (s : Machine) (f : Fields) : Effect Plan := do
  let h := f.head
  let pc := s.core.pc + (Fields.codec.write f).length
  if pc ≥ 2^64 then throw .address
  let next := {s with core := {s.core with pc}}
  let keep ← next.read (.vec (if h.vex then h.v else f.regIndex) 128)
  let b ← next.read (f.vrm 64)
  let z := SSE.minmax .f64 (h.op == 0x5f) (Lane.copy 64 keep) (Lane.copy 64 b)
  return .exact (← (next.raise z.status).write h.vex (f.vec 128) (Ymm.merge 64 keep z.value))

def issue (s : Machine) : Effect Plan :=
  if MXCSR.valid s.mxcsr then
    match s.core.mem.fetch s.core.pc with
    | some i => s.exec i
    | none =>
      match readSD (s.core.mem.window s.core.pc 15) with
      | some f => s.execSD f
      | none => .error .fetch
  else .error .unsupported

end Oath.X64.Machine
