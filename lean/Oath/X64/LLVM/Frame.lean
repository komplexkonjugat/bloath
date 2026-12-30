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
  | .upper | .depth | .stale => if w == 32 || w == 64 then some v else none
  | _ => if w == 64 then some v else none

abbrev Bank := Nat → Value

def keep (n : Nat) := Regs.saved.any fun r => r.val == n

def preserve (regs : Bank) : Bank := fun n => if keep n then regs n else .unknown

structure Cell where
  addr : Int
  width : Nat
  data : Value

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

def initial (abi : ABI) (pc : Nat) (stale : Bool) : File :=
  let base : Bank := fun n => if keep n then .saved n else .unknown
  let regs := abi.inputs.foldl (fun (r : Bank) p => match p.channel with
    | .integer i => fun n => if n == i.val then .input (argument p) p.width else r n
    | _ => r) base
  let vec := abi.inputs.foldl (fun (r : Bank) p => match p.channel with
    | .vector _ i => fun n => if n == i.val then .input (argument p) p.width else r n
    | _ => r) (fun _ => .unknown)
  {pc,regs,xmm := vec,code := if stale then .stale else .word (.lit 0),diagnostic := stale}

namespace File

def gp (s : File) (i : Nat) := if i == 4 then Value.stack s.sp else s.regs i

def set (s : File) (i : Nat) (v : Value) :=
  {s with regs := fun j => if j == i then v else s.regs j}

def put (s : File) (i w : Nat) (high : Bool) (v : Value) : Option File := do
  guard (i != 4)
  if w == 64 then return s.set i v
  let v ← v.narrow w
  if w == 32 then return s.set i v
  let .word x := v | none
  let .word old := s.regs i | none
  return s.set i (.word (.put w high old x))

theorem splice {s : File} (ok : s.put i w h (.word x) = some u) (small : w < 32)
    (old : s.regs i = .word a) :
    u.regs i = .word (.put w h a (x.low w)) := by
  have ne : w ≠ 64 := Nat.ne_of_lt (Nat.lt_trans small (by decide))
  simp only [put,guard,Nat.beq_eq_true_eq,ne,Nat.ne_of_lt small,ite_false,Value.narrow,old] at ok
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
  match s.gp (← a.base) with
  | .stack i => return .stack (i+a.offset)
  | .tls i => return .tls (i+a.offset)
  | _ => none

def load (s : File) (v : Value) (w : Nat) : Option Value := do
  match v with
  | .stack i =>
    let c ← s.cells.find? fun c => decide (c.addr = i) && c.width == w
    return c.data
  | .tls i =>
    if i = 0x430 ∧ w = 32 then return s.code
    if i = 0x434 ∧ w = 8 then return .word (.lit 0)
    if i = 0x488 ∧ w = 64 then return s.parent
    if i = 0x5b8 ∧ w = 32 ∧ s.depthOK then return .depth
    if i = 0x5bc ∧ w = 32 then return .upper
    none
  | _ => none

def save (s : File) (dst : Value) (w : Nat) (v : Value) : Option File := do
  match dst with
  | .stack i =>
    let cell : Cell := ⟨i,w,v⟩
    guard (s.sp ≤ i && cell.endAt ≤ 0 && s.jump.all fun j =>
      cell.endAt ≤ j.buffer || j.buffer+256 ≤ i)
    return {s with cells := store s.cells cell}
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
    if i = 0x5b8 ∧ w = 64 then
      guard (v = .restored)
      return {s with depthOK := true}
    none
  | _ => none

def read (s : File) (w : Nat) : Operand → Option Value
  | .imm x n => some (.word (.lit (Word.sext n w x)))
  | .reg i n false => (s.gp i).narrow n
  | .reg i _ true => do
    let .word x := s.gp i | none
    return .word ((Expr.binary .shr 64 x (.lit 8)).low 8)
  | .vec i _ => (s.xmm i).narrow w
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

def bits : Value → Option Expr
  | .word x => some x
  | _ => none

theorem bits_eq {v : Value} (h : bits v = some x) : v = .word x := by
  cases v <;> cases h; rfl

def report (s : File) (a : ABI) : Option Answer := do
  guard (decide (s.sp = 0) && s.saved && decide (s.parent = .parent) && s.jump.isNone &&
    s.depthOK && !s.diagnostic)
  let x ← bits (← (if a.vector then s.xmm 0 else s.regs 0).narrow a.width)
  match s.caught with
  | some k =>
    guard (s.code = .word (.lit (k+1)) ∧ k < 21 ∧ x = .lit 0)
    return .fault k
  | none =>
    guard (s.code = .word (.lit 0))
    return .value x

end File
end Oath.X64.LLVM.Target
