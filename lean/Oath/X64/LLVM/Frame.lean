import Oath.X64.LLVM.Entry

/- The symbolic target uses link coordinates and offsets relative to the
   incoming RSP and this thread's TLS block. Only stack bytes below the
   caller's return address are writable. A store invalidates all aliases,
   including wider cells. Unknown upper halves of arguments are opaque. -/
namespace Oath.X64.LLVM.Target
open Oath.BIR.Generic (FP)
set_option backward.match.sparseCases false

inductive Value where
  | word (x : Expr)
  | input (x : Expr) (width : Nat)
  | saved (reg : Nat)
  | stack (offset : Int)
  | tls (offset : Int)
  | image (addr : Nat)
  | parent | stale | depth | upper | shifted | restored | unknown
  deriving DecidableEq

def Value.narrow (w : Nat) (v : Value) : Option Value :=
  match v with
  | .word x => some (.word (x.low w))
  | .input x n => if w ≤ n then some (.word (x.low w)) else none
  | .upper | .depth | .stale => if w = 32 ∨ w = 64 then some v else none
  | _ => if w == 64 then some v else none

abbrev Bank := Nat → Value

def keep (n : Nat) := Regs.saved.any fun r => r.val == n

def preserve (regs : Bank) : Bank := fun n => if keep n then regs n else .unknown

structure Cell where
  addr : Int
  width : Nat
  data : Value
  deriving DecidableEq

def Cell.endAt (c : Cell) := c.addr + (c.width/8 : Nat)

def store (cs : List Cell) (d : Cell) :=
  d :: cs.filter fun c => c.endAt ≤ d.addr || d.endAt ≤ c.addr

theorem overwritten {cs : List Cell} {c d : Cell} (mem : c ∈ store cs d) (ne : c ≠ d) :
    c.endAt ≤ d.addr ∨ d.endAt ≤ c.addr := by
  have h := (List.mem_filter.mp ((List.mem_cons.mp mem).resolve_left ne)).2
  simpa only [Bool.or_eq_true,decide_eq_true_eq] using h

structure Jump where
  pc : Nat
  sp : Int
  regs : Bank
  buffer : Int

inductive Status where
  | unknown
  | compare (w : Nat) (x y : Expr)
  | zero (w : Nat) (x : Expr)
  | nonzero
  | sum (w : Nat) (sub : Bool) (x y : Expr)
  | product (w : Nat) (signed : Bool) (x y : Expr)

structure File where
  pc : Nat
  regs : Bank
  xmm : Bank
  sp : Int := 0
  cells : List Cell := []
  flags : Status := .unknown
  code : Value
  diagnostic : Bool
  parent : Value := .parent
  jump : Option Jump := none
  caught : Option Nat := none
  depthOK : Bool := true
  serial : Nat := 0

-- Negative offsets are spills. Positive offsets are relative to the TLS
-- block. Both use the same byte-overlap rule. Offset 0 is never writable.
-- In the Blood 0.0.27 Linux cdylib the runtime array starts at 0x4b0.
-- The two halves of the saved word are at 0x5c8 and 0x5cc.
def reserved (stale : Bool) : List Cell :=
  [⟨0x430,32,if stale then .stale else .word (.lit 0)⟩,
   ⟨0x434,8,.word (.lit 0)⟩,⟨0x488,64,.parent⟩,
   ⟨0x5c8,32,.depth⟩,⟨0x5cc,32,.upper⟩,
   ⟨0x30,8,if stale then .unknown else .word (.lit 0)⟩]

def intArg (r : Bank) (p : Structural.Numeric.Input) : Bank :=
  match p.channel with
  | .integer i => fun n => if n == i.val then .input (argument p) p.width else r n
  | _ => r

def vecArg (r : Bank) (p : Structural.Numeric.Input) : Bank :=
  match p.channel with
  | .vector _ i => fun n => if n == i.val then .input (argument p) p.width else r n
  | _ => r

def initial (abi : ABI) (pc : Nat) (stale : Bool) : File :=
  let base : Bank := fun n => if keep n then .saved n else .unknown
  let regs := abi.inputs.foldl intArg base
  let vec := abi.inputs.foldl vecArg (fun _ => .unknown)
  {pc,regs,xmm := vec,cells := reserved stale,
    code := if stale then .stale else .word (.lit 0),diagnostic := stale}

namespace File

def gp (s : File) (i : Nat) := if i == 4 then Value.stack s.sp else s.regs i

def set (s : File) (i : Nat) (v : Value) :=
  {s with regs := fun j => if j == i then v else s.regs j}

def patch (s : File) (i w : Nat) (high : Bool) (v : Value) : Option File := do
  let .word x := v | none
  let .word old := s.regs i | none
  return s.set i (.word (.put w high old (x.low w)))

def put (s : File) (i w : Nat) (high : Bool) (v : Value) : Option File := do
  guard (i ≠ 4 ∧ i < 16 ∧ (w = 64 ∨ w = 32 ∨ w = 16 ∨ w = 8) ∧ (high → w = 8))
  if w == 64 then return s.set i v
  if w == 32 then return s.set i (← v.narrow w)
  s.patch i w high v

theorem splice {s : File} (ok : s.put i w h (.word x) = some u) (small : w < 32)
    (old : s.regs i = .word a) :
    u.regs i = .word (.put w h a (x.low w)) := by
  have ne : w ≠ 64 := Nat.ne_of_lt (Nat.lt_trans small (by decide))
  simp only [put,guard,Nat.beq_eq_true_eq,ne,Nat.ne_of_lt small,ite_false,patch,old] at ok
  split at ok
  · cases ok; exact ite_eq_left (Nat.beq_eq_true_eq _ _ |>.mpr rfl)
  · contradiction

def adjust (s : File) (amount : Int) : Option File := do
  let sp := s.sp + amount
  guard (-4096 ≤ sp && sp ≤ 0 && s.jump.all fun j => sp ≤ j.buffer)
  return {s with sp,cells := s.cells.filter fun c => sp ≤ c.addr}

def aligned (s : File) := decide ((s.sp+8)%16 = 0)

def clobber (s : File) :=
  {s with regs := preserve s.regs, xmm := fun _ => .unknown,flags := .unknown}

def pointer (s : File) (a : Address) : Option Value := do
  guard a.index.isNone
  if a.rip then return .image (Word.wrap 64 (s.pc + a.offset))
  let j ← a.base
  guard (j < 16)
  match s.gp j with
  | .stack i => return .stack (i+a.offset)
  | .tls i => return .tls (i+a.offset)
  | _ => none

def lookup (s : File) (i : Int) (w : Nat) : Option Value := do
  let c ← s.cells.find? fun c => decide (c.addr = i) && c.width == w
  return c.data

def slot : Value → Option Int
  | .stack i => if i < 0 then some i else none
  | .tls i => if 0 < i then some i else none
  | _ => none

def load (s : File) (v : Value) (w : Nat) : Option Value := do
  s.lookup (← slot v) w

def update (s : File) (dst : Value) (w : Nat) (v : Value) : Option File := do
  match dst with
  | .stack i =>
    let cell : Cell := ⟨i,w,v⟩
    guard (-4096 ≤ i ∧ s.sp ≤ i ∧ cell.endAt ≤ 0 ∧
      (s.jump.all fun j => cell.endAt ≤ j.buffer || j.buffer+256 ≤ i) = true)
    return s
  | .tls i =>
    if i = 0x430 ∧ w = 32 then
      guard (s.caught.isNone && decide (v = .word (.lit 0)))
      return {s with code := v}
    if i = 0x30 ∧ w = 8 then
      guard (s.caught.isNone && decide (v = .word (.lit 0)))
      return {s with diagnostic := false}
    if i = 0x488 ∧ w = 64 then
      let j ← s.jump
      if v = .parent then
        guard (s.parent = .stack j.buffer)
        return {s with parent := v,jump := none}
      guard (v = .stack j.buffer)
      return {s with parent := v}
    if i = 0x5c8 ∧ w = 64 then
      guard (v = .restored)
      return {s with depthOK := true}
    none
  | _ => none

def allocated (i : Int) (w : Nat) : Prop :=
  (-4096 ≤ i ∧ i < 0 ∧ i + (w/8 : Nat) ≤ 0) ∨ (0 < i ∧ i + (w/8 : Nat) ≤ 0x5d8)

instance (i w) : Decidable (allocated i w) := by unfold allocated; infer_instance

def save (s : File) (dst : Value) (w : Nat) (v : Value) : Option File := do
  let i ← slot dst
  guard (allocated i w ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64))
  let r ← s.update dst w v
  return {s with
    cells := store s.cells ⟨i,w,v⟩,code := r.code,diagnostic := r.diagnostic,parent := r.parent,
    depthOK := r.depthOK,jump := if r.jump.isNone then none else s.jump}

def narrow (s : File) (i w : Nat) : Option Value := do
  guard (i < 16 ∧ w ≤ 64)
  (s.gp i).narrow w

def read (s : File) (w : Nat) : Operand → Option Value
  | .imm x n => some (.word (.lit (Word.sext n w x)))
  | .reg i n false => s.narrow i n
  | .reg i n true => do
    guard (i < 16 ∧ n = 8)
    let .word x := s.gp i | none
    return .word ((Expr.binary .shr 64 x (.lit 8)).low 8)
  | .vec i _ => do
    guard (i < 16 ∧ w ≤ 64)
    (s.xmm i).narrow w
  | .mem a n => do s.load (← s.pointer a) n
  | _ => none

def scalar (s : File) (w : Nat) (a : Operand) : Option Expr := do
  let .word x ← s.read w a | none
  return x

def write (s : File) (dst : Operand) (v : Value) : Option File := do
  match dst with
  | .reg i w high => s.put i w high v
  | .mem a w => s.save (← s.pointer a) w v
  | _ => none

def push (s : File) (i : Nat) : Option File := do
  let r ← s.adjust (-8)
  r.save (.stack r.sp) 64 (s.gp i)

def pop (s : File) (i : Nat) : Option File := do
  let v ← s.load (.stack s.sp) 64
  (← s.adjust 8).put i 64 false v

def saved (s : File) := Regs.saved.all fun i => decide (s.regs i.val = .saved i.val)

def intact (s : File) :=
  (s.lookup 0x5c8 32 = some .depth ∧ s.lookup 0x5cc 32 = some .upper) ∨
    s.lookup 0x5c8 64 = some .restored

instance (s : File) : Decidable s.intact := by unfold intact; infer_instance

def bits : Value → Option Expr
  | .word x => some x
  | _ => none

theorem bits_eq {v : Value} (h : bits v = some x) : v = .word x := by
  cases v <;> cases h; rfl

def report (s : File) (a : ABI) : Option Answer := do
  guard (a.valid && decide (s.sp = 0) && s.saved && decide (s.parent = .parent) && s.jump.isNone &&
    s.depthOK && !s.diagnostic && decide (s.lookup 0x430 32 = some s.code ∧
      s.lookup 0x488 64 = some .parent ∧ s.lookup 0x434 8 = some (.word (.lit 0)) ∧
      (s.caught.isSome = true ∨ s.lookup 0x30 8 = some (.word (.lit 0))) ∧ s.intact))
  let x ← bits (← (if a.vector then s.xmm 0 else s.regs 0).narrow a.width)
  match s.caught with
  | some k =>
    guard (s.code = .word (.lit (Trap.code k)) ∧ k < 15 ∧ x = .lit 0)
    return .fault k
  | none =>
    guard (s.code = .word (.lit 0))
    return .value x

end File
end Oath.X64.LLVM.Target
