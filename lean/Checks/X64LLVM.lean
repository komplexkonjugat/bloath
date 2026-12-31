import Oath.X64.LLVM.Replay

/- Small kernel controls for the same symbolic operations and exit checks
   used by the full image tests. -/
namespace Checks.X64LLVM
open Oath.X64 Oath.X64.LLVM
open Oath.X64.LLVM.Target (File)
set_option backward.match.sparseCases false

def abi : ABI := ⟨[],32,false⟩

def start : File := ((LLVM.Target.initial abi 0 false).set 0 (.word (.lit 0x12340000))).set 1
  (.word (.lit 1))

def result (op : Mnemonic) (w : Nat) := do
  let r ← start.compute op [.reg 0 w,.reg 1 w]
  let a ← r.report abi
  return a.eval ⟨fun _ => 0,fun _ => 0⟩

def arithmetic := decide (result .add 32 = some (.normal 0x12340001) ∧
  result .sub 32 ≠ some (.normal 0x12340001))

def clobber := decide (result .mov 32 = some (.normal 1) ∧
  result .mov 8 = some (.normal 0x12340001) ∧ result .mov 16 ≠ some (.normal 1))

def branch (cc : Nat) : Option Nat := do
  let s ← (start.set 0 (.word (.lit 0x7fffffff))).compute .add [.reg 0 32,.reg 1 32]
  let j ← LLVM.Target.branch s.flags cc {s with pc := 2} {s with pc := 3}
  let .run t := j.move.pick ⟨fun _ => 0,fun _ => 0⟩ | none
  return t.pc

def flags := decide (branch 0 = some 2 ∧ branch 1 = some 3 ∧ branch 2 = some 3 ∧
  branch 4 = none)

def zero := start.set 0 (.word (.lit 0))

def reset := decide (zero.report abi = some (.value (.lit 0)) ∧
  ({zero with code := .stale} : File).report abi = none ∧
  ({zero with diagnostic := true} : File).report abi = none)

def sentinel := decide (({zero with caught := some 4} : File).report abi = none ∧
  ({zero with
    caught := some 4,code := .word (.lit 5),
    cells := LLVM.Target.store zero.cells ⟨0x430,32,.word (.lit 5)⟩} : File).report abi = some (.fault 4) ∧
  ({start with
    caught := some 4,code := .word (.lit 5),
    cells := LLVM.Target.store start.cells ⟨0x430,32,.word (.lit 5)⟩} : File).report abi = none)

def boolean : ABI := ⟨[⟨0,1,.integer GP.rdi⟩],1,false⟩

def pushed := do
  let s ← (LLVM.Target.initial boolean 0 false).push 3
  let a ← s.push 7
  let b ← a.pop 3
  let c ← b.push 3
  let d ← c.pop 0
  let z ← d.pop 3
  return z.report boolean

-- Save RBX, copy RDI to RBX and then RBX to RAX using 57 5b 53 58,
-- and restore RBX. The physical low byte survives both stack copies.
def dirtyStack : Effect State := do
  let mem := ByteMap.empty.install 8 (Array.replicate 16 0) true true false
  let s : State := {pc := 0,mem,regs := (Regs.zero.write GP.rsp 64 24).write GP.rdi 64 254}
  let s ← s.single .push (.reg 3 64)
  let s ← s.single .push (.reg 7 64)
  let s ← s.single .pop (.reg 3 64)
  let s ← s.single .push (.reg 3 64)
  let s ← s.single .pop (.reg 0 64)
  s.single .pop (.reg 3 64)

def dirtyBool :=
  dirtyStack.toOption.any fun core =>
  let m : Machine := {core}
  decide (m.core.regs.read GP.rax 1 = some 0 ∧ SysV.Result.rax.read m 8 = some 254 ∧
    Replay.value boolean m = none ∧ pushed = some none ∧
    ({boolean with width := 32} : ABI).valid = false ∧
    ({boolean with inputs := []} : ABI).valid = false)

-- The getter is run after the export. A trap cannot be justified by
-- a zero sentinel alone if no installed getter execution returns its code.
theorem trapGetter (ok : Replay.invoke bir elf name h ρ m sidecar = some r)
    (fail : r.answer = .trap k) :
    ∃ c g bytes ls start out, check bir elf name = some c ∧ Replay.value c.abi r.cpu = some 0 ∧
      selectExport c.image.elf.symbols (ascii "blood_last_trap_code") = some g ∧
      c.image.atVA g.value g.size = some bytes ∧ decodeStream g.value bytes.toList = some ls ∧
      Replay.Returned c.image h ls start out ∧ SysV.returned start out = true ∧
      out.core.regs.read GP.rax 32 = some (Trap.code k) := by
  obtain ⟨c,checked,_,call,_⟩ := Replay.corresponds ok
  obtain ⟨zero,wire,_⟩ := Replay.sentinel call fail
  obtain ⟨g,bytes,ls,_,start,out,find,read,decode,_,_,steps,ret,code⟩ := Replay.getter wire
  exact ⟨c,g,bytes,ls,start,out,checked,zero,find,read,decode,steps,ret,code⟩

theorem changed (decode : Oath.BIR.Generic.V31.decodeModule bir = some m)
    (sel : select m name = some a) (read : LLVM.Target.read elf name = some e)
    (src : sourceTree m a = some t) (target : LLVM.Target.tree e a stale = some u)
    (diff : t.eval ρ ≠ u.eval ρ) (sidecar : Option Hint) :
    validate bir elf name sidecar = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨c,_,h⟩ := validated ok
  cases Option.some.inj (decode.symm.trans h.decoded)
  cases Option.some.inj (sel.symm.trans h.selected)
  cases Option.some.inj (read.symm.trans h.file)
  exact disagreement h.toChecked src target diff

theorem elided (op : Neutral) (sn : signaling f x = true) (payload : Nat) :
    choose f (Neutral.result f x op) payload ≠ x := by
  intro eq
  by_cases small : x < 2^f.width
  · exact Bool.false_ne_true ((Neutral.reject sn).symm.trans (elision_domain small eq))
  · have ok : Oath.BIR.Generic.Produced f (Neutral.result f x op) (choose f (Neutral.result f x op) payload) :=
      choice
    rw [eq] at ok
    exact Neutral.no_elision op sn ok

end Checks.X64LLVM
