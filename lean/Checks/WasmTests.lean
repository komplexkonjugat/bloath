import Checks.Wasm
import Checks.WasmExecution
import Checks.Support

namespace Checks.Wasm
open Oath.Wasm

private def refuse (label : String) (input : Bytes) : IO Unit :=
  require s!"Wasm: {label}" (decode input).isNone

def tests : IO Unit := do
  require "Wasm: two guard sites share a cold handler" (checkEntry guards runName expected)
  require "Wasm: all sections and imported index prefix"
    ((decode mixed).any mixedOK && (readEntry mixed mixName).any fun e =>
      e.root == 3 && e.members.map Definition.index == [1,3,2])
  require "Wasm: exact float bits, signed i64 and standard SIMD"
    ((decode vector).map Module.code == some [⟨[],vectorOps⟩])
  -- Both edits remain valid Wasm with the same parameter and result types.
  for (label,offset,value) in [("handler",54,1),("local",67,2)] do
    let edited := guards.set offset value
    require s!"Wasm: stale {label} binding"
      ((readEntry edited runName).isSome && !checkEntry edited runName expected)
  let imported := mixed.set 74 0
  require "Wasm: an imported function supplies no entry body"
    ((decode imported).isSome && (readEntry imported mixName).isNone)
  refuse "truncated code" (guards.take 104)
  refuse "trailing byte" (guards ++ [0])
  refuse "duplicate section" (guards ++ [10,1,0])
  refuse "section order" (guards ++ [4,1,0])
  refuse "missing data count" (mixed.take 87 ++ mixed.drop 90)
  refuse "overlong section size" (magic ++ [1,128,128,128,128,128,0])
  refuse "truncated section size" (magic ++ [1,128])
  for (label,offset,value) in [("magic",0,1),("version",4,2),("section tail",9,10),
      ("type index",22,2),("export",38,3),("function body size",42,27),
      ("local",49,3),("block signature",52,2),("call",54,3),("orphan else",50,5),
      ("alignment",80,3),("non-byte",85,256)] do
    refuse label (guards.set offset value)
  for (label,offset,value) in [("import type",27,2),("memory maximum",45,0),
      ("immutable global write",50,0),("start type",77,2),("element function",86,4),
      ("data count",89,1),("data index",103,2),("branch depth",131,3),
      ("memory index",154,1),("global",165,1),("indirect type",172,2),
      ("indirect table",173,1),("custom name",192,255)] do
    refuse label (mixed.set offset value)
  refuse "SIMD lane" (vector.set 100 4)
  refuse "reserved SIMD" (vector.set 63 0x9a)
  for op in [0x100:0x114] do
    refuse "relaxed SIMD" ((vector.set 63 (0x80 + op - 0x100)).set 64 2)
  IO.println "Checked Wasm sections, entry bindings, shared handler, memory, floats and SIMD"
  require "Wasm: loop, recursion and result-bearing branch table" (Execution.countOK 3 10)
  require "Wasm: start, data segments and indirect call" Execution.mixedRun
  require "Wasm: little-endian store, overlapping copy and fill" Execution.memoryOK
  require "Wasm: growth, refusal and maximum" Execution.growOK
  require "Wasm: scalar and SIMD quiet NaN replies" Execution.choicesOK
  require "Wasm: cold stores and skipped stack restoration" Execution.abiOK
  require "Wasm: invalid operand and label types" Execution.badStacks
  require "Wasm: memory and indirect call traps" Execution.badMemory
  require "Wasm: signaling NaN, sign edit and bad lane" Execution.badChoices
  require "Wasm: canonical results for 0/0 and canonical input lanes" Execution.badPayloads
  require "Wasm: wrong trap code, origin, function or reserved word" Execution.badRecords
  require "Wasm: poisoned instance" Execution.noReuse
  IO.println "Checked Wasm typed execution, recursion, memory, NaN choices, trap records and poisoning"

end Checks.Wasm
