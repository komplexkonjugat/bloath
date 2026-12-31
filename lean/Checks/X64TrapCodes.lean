import Checks.X64SharedExec
import Checks.X64FallbackExec

/- Blood 0.0.28 BirTrapKind order, with the public one-based code from
   TRAPS. The last six non-BIR slots before Deadlock are deliberately
   absent. The native probe calls the getter on the same thread. -/
namespace Checks.X64TrapCodes
open Oath.X64 Oath.X64.Structural Oath.BIR.Generic

def codes := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,21]

def args (a b : Nat) := ["blood_entry","0",toString a,toString b,"13","21","22","23","24","25"]

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let live := (← IO.getEnv "OATH_X64_LLVM") == some "1"
  let app ← if live then X64FallbackExec.probe dir else pure ""
  let bir ← faultBytes "midpoint_u32"
  require "midpoint trap site" ((bir.drop 1136).take 4 == [4,4,1,0])
  require "invalid wire trap" (V31.decodeModule (bir.set 1137 15)).isNone
  for (expected,k) in codes.zipIdx do
    let label := s!"trap ordinal {k}, public code {expected}"
    let some m := V31.decodeModule (bir.set 1137 k) | throw (IO.userError label)
    require label ((fetch m.image.code ⟨0,11,0⟩).any (fun row => decide (row.action = .trap k)) &&
      Trap.ordinal (expected-1) == some k && Trap.code k == expected &&
      decide (TLS.observe ⟨0,false,expected⟩ 0 = some (.trap k)))
    let some (p,_) := DSO.compile m | throw (IO.userError label)
    let some elf := DSO.emitElf m | throw (IO.userError label)
    require label (DSO.validate m elf)
    for (a,b,answer) in [(9,8,Outcome.trap k),(7,100,.normal 53)] do
      let call := X64SharedExec.load elf p [.word a,.word b]
      require (label ++ ": modeled invocation and getter")
        ((DSO.check m elf call).any fun r => X64SharedExec.returned p r answer)
    if live then
      let path := dir / s!"trap-{k}.so"
      IO.FS.writeBinFile path ⟨elf⟩
      let out ← IO.Process.run {cmd := app,args := (path.toString :: args 9 8 ++ args 7 100).toArray}
      require s!"{label}: native getter and reset, got {out}"
        (out.trimAscii.toString == s!"0 {expected}\n53 0")
  let via := if live then " and 30 dlopen calls" else ""
  IO.println s!"Checked all 15 v33 trap ordinals, ELF validation, TLS codes{via}"

end Checks.X64TrapCodes
