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
  ({zero with caught := some 4,code := .word (.lit 5)} : File).report abi = some (.fault 4) ∧
  ({start with caught := some 4,code := .word (.lit 5)} : File).report abi = none)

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
  have ok : Oath.BIR.Generic.Produced f (Neutral.result f x op) (choose f (Neutral.result f x op) payload) :=
    choice
  rw [eq] at ok
  exact Neutral.no_elision op sn ok

end Checks.X64LLVM
