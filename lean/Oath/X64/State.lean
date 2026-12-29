import Oath.X64.Regs
import Oath.X64.Flags
import Oath.X64.Memory

namespace Oath.X64
set_option backward.match.sparseCases false

-- A refused observation is distinct from an architectural exception.
inductive Fault where
  | fetch | read | write | address | divide | ud | breakpoint
  | undefinedFlag | undefinedValue | unsupported
  deriving DecidableEq

abbrev Effect := Except Fault

def need (fault : Fault) : Option α → Effect α
  | some x => .ok x
  | none => .error fault

structure State where
  pc : Nat
  regs : Regs := Regs.zero
  flags : Flags := {}
  mem : ByteMap := ByteMap.empty

def Operand.width : Operand → Nat
  | .reg _ w _ | .mem _ w | .imm _ w | .rel _ w | .vec _ w => w

namespace State
open Word

def gp (s : State) (i : GP) (w := 64) (high := false) : Effect Nat :=
  need .undefinedValue (s.regs.read i w high)

def put (s : State) (i : GP) (v : Nat) (w := 64) (high := false) : State :=
  {s with regs := s.regs.write i w v high}

def index (n : Nat) : Effect GP :=
  if h : n < 16 then .ok ⟨n,h⟩ else .error .unsupported

def component (s : State) : Option Nat → Effect Nat
  | none => .ok 0
  | some n => do s.gp (← index n)

-- Operand evaluation uses the fall-through PC, including any trailing
-- immediate. LEA computes this address without loading a byte.
def address (s : State) (a : Address) : Effect Nat := do
  let base ← if a.rip then pure s.pc else s.component a.base
  let idx ← s.component a.index
  return wrap 64 ((base : Int) + idx*a.scale + a.offset)

def load (s : State) (a w : Nat) : Effect Nat :=
  need .read (s.mem.load a (w/8))

def store (s : State) (a w v : Nat) : Effect State := do
  let m ← need .write (s.mem.store a (w/8) v)
  return {s with mem := m}

def read (s : State) : Operand → Effect Nat
  | .reg n w high => do s.gp (← index n) w high
  | .mem a w => do s.load (← s.address a) w
  | .imm x _ => .ok x
  | _ => .error .unsupported

def source (s : State) (w : Nat) : Operand → Effect Nat
  | .imm x n => .ok (sext n w x)
  | a => s.read a

def write (s : State) (d : Operand) (v : Nat) : Effect State :=
  match d with
  | .reg n w high => do return s.put (← index n) v w high
  | .mem a w => do s.store (← s.address a) w v
  | _ => .error .unsupported

def undef (s : State) : Operand → Effect State
  | .reg n _ _ => do return {s with regs := s.regs.set (← index n) none}
  | _ => .error .undefinedValue

def condition (s : State) (cc : Nat) := need .undefinedFlag (s.flags.condition cc)

theorem missing_flag (s : State) (h : s.flags.condition cc = none) :
    s.condition cc = .error .undefinedFlag := by rw [condition,h]; rfl

-- SysV integer return obligations for a plain near call. The entry
-- stack pointer addresses the saved return PC.
def returned (entry out : State) (resume : Nat) : Bool :=
  entry.regs.preserved out.regs && out.pc == resume &&
    match entry.regs.read GP.rsp, out.regs.read GP.rsp with
    | some sp, some top => top == sp+8
    | _,_ => false

theorem returned_saved {entry out : State} (h : entry.returned out resume = true)
    (mem : i ∈ Regs.saved) : ∃ v, entry.regs.value i = some v ∧ out.regs.value i = some v :=
  Regs.callee_saved (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 mem

theorem clobber {entry out : State} (mem : i ∈ Regs.saved)
    (ne : entry.regs.value i ≠ out.regs.value i) : entry.returned out resume = false := by
  cases h : entry.returned out resume with
  | false => rfl
  | true =>
    obtain ⟨_,a,b⟩ := returned_saved h mem
    exact False.elim (ne (a.trans b.symm))

end State
end Oath.X64
