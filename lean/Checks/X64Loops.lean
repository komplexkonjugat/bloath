import Oath.X64.LLVM.Loops.Validate

/- Small kernel reductions for the same transitions used by the ELF
   validator. The larger tests mutate the decoded objects themselves. -/
namespace Checks.X64Loops
open Oath.X64 Oath.X64.LLVM Oath.X64.LLVM.Loops
set_option backward.match.sparseCases false

def i := Expr.arg 0 32
def n := Expr.arg 1 32
def latch (d : Nat) :=
  let next := Expr.bin .add 32 i (.lit d)
  Loops.select [.le n next,.lt i n] (.bin .eq 32 next n)

def ctx : Loops.Context := ⟨[],-16384,false⟩
def start : Loops.Frame := ⟨LLVM.Target.initial ⟨[],32,false⟩ 0 false,none,[],none,0⟩

def stack : Option Loops.Frame := do
  let a ← adjust start ctx true 4096 32
  let b ← compute a.val ctx .mov [.mem ⟨false,some 4,none,1,0⟩ 64,.imm 0 32]
  let c ← adjust b.val ctx true 4096 32
  let d ← compute c.val ctx .mov [.mem ⟨false,some 4,none,1,0⟩ 64,.imm 0 32]
  return (← adjust d.val ctx true 120 32).val

def probes :=
  stack.any (fun s => !s.probe && decide (s.file.sp = -8312 ∧ s.probed = -8192)) &&
  (adjust start ctx true 8192 32).isNone &&
  (adjust start ctx true 4096 32).any fun s =>
    (compute s.val ctx .sub [.reg 4 64,.imm 4096 32]).isNone &&
    (compute s.val ctx .mov [.mem ⟨false,some 4,none,1,8⟩ 64,.imm 0 32]).isNone

def splitProbe :=
  (compute start ctx .sub [.reg 4 64,.imm 2048 32]).any fun a =>
    (compute a.val ctx .sub [.reg 4 64,.imm 2049 32]).isNone &&
    (compute a.val ctx .sub [.reg 4 64,.imm 2048 32]).any fun b =>
      b.val.probe && (compute b.val ctx .nop []).isNone &&
      (compute b.val ctx .sub [.reg 4 64,.imm 8 8]).isNone &&
      (compute b.val ctx .mov [.mem ⟨false,some 4,none,1,0⟩ 64,.imm 0 32]).any fun c =>
        !c.val.probe && decide (c.val.probed = -4096)

def bitFile := ((start.file.set 0 (.word (.arg 2 8))).set 1 (.word (.arg 3 3)))
def bitFrame : Loops.Frame := {start with file := bitFile}
def flags :=
  (bt bitFrame ctx 0 1).any (fun a =>
    (predicate a.val 1).isSome && (predicate a.val 0).isNone) &&
  (inc bitFrame ctx 0 32).any (fun b =>
    (predicate b.val 0).isSome && (predicate b.val 1).isNone)

def array (mask : Nat) : Loops.Frame :=
  let f := ({bitFile with sp := -128}).set 2 (.word (.lit mask))
  {start with file := f,base := some (-128),events := [
    .read (.array 64) (.arg 3 3) (.arg 2 8),
    .write 64 (.arg 3 3) (.bin .bor 8 (.arg 2 8) (.lit 4))]}

def footprint :=
  (or8 (array 4) ctx 4 1 0 2).isSome && (or8 (array 8) ctx 4 1 0 2).isNone &&
  (or8 (array 4) ctx 4 1 1 2).isNone &&
  (shlByte bitFrame ctx 0 1).isSome &&
  (shlByte {bitFrame with file := bitFile.set 1 (.word (.arg 3 4))} ctx 0 1).isNone &&
  (spill start ctx ⟨false,some 4,none,1,8⟩ 64 (.reg 0 64)).isNone

def view : Loops.Frame :=
  let f := ((bitFile.set 3 (.word (.arg 4 64))).set 5 (.word i))
  {start with file := f,events := [.read (.slice (.arg 4 64) n) i (.arg 5 32)]}

def stride :=
  (compute view ctx .cmp [.mem (sliceAddr 3 5) 32,.reg 0 32]).isSome &&
  (compute view ctx .cmp [.mem ⟨false,some 3,some 5,2,0⟩ 32,.reg 0 32]).isNone

-- A regenerated instruction index cannot rescue a changed write. Use
-- a concrete address in the caller's region at any execution prefix.
theorem outside (hit : Loops.check bir elf name = some c)
    (image : b.image = c.image) (init : Arch.Installed b h c.interface.abi)
    (safe : Safe b (bottom b.image) b.start.core.mem) (domain : Domain c.interface b (bottom b.image) xs)
    (path : Oath.Ground.Path (Loops.Step b.image h) {cpu := b.start} k s)
    (privateToCaller : Outside b (bottom b.image) q) :
    s.cpu.core.mem.cell q = b.start.core.mem.cell q := by
  have arch := (Loops.sound hit).architectural b h xs image init safe domain .frozen
  exact (arch.prefixes _ _ path).1 _ privateToCaller

theorem regenerated (fail : Loops.validate bir elf name = false) (hint : Hint) :
    Loops.validate bir elf name (some hint) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,hit,_⟩ := Loops.validated ok
  rw [Loops.validate,hit] at fail
  contradiction

end Checks.X64Loops
