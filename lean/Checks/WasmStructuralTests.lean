import Checks.WasmStructural

namespace Checks.Wasm.Structural
open Oath.Wasm Oath.Wasm.Structural
open Oath.BIR.Generic (Integer Arithmetic)

-- Outer countdown r0, inner countdown r4. Reset the latter on every
-- outer iteration. Back edges 4 -> 3 and 5 -> 1 share the dispatcher.
private def loops : Program :=
  let t : Integer := ⟨8,false⟩
  ⟨0,[⟨0,1,1,5⟩],
    rows 0 0 [.copy (.reg 0) (.slot 0) false,.literal 1 1,.literal 2 0,.literal 3 0,.jump 1] ++
    rows 0 1 [.binary 4 t 25 0 3,.branch 4 2 6] ++
    rows 0 2 [.copy (.reg 4) (.reg 0) false,.jump 3] ++
    rows 0 3 [.switch 4 [(0,5)] 4] ++
    rows 0 4 [.binary 2 t 5 2 1,.binary 4 t 6 4 1,.jump 3] ++
    rows 0 5 [.binary 0 t 6 0 1,.jump 1] ++ rows 0 6 [.ret 2]⟩

private def signed (op : Arithmetic) : Program :=
  ⟨0,[⟨0,2,2,3⟩],rows 0 0 [.copy (.reg 0) (.slot 0) false,.copy (.reg 1) (.slot 1) false,
    .guard (.arithmetic 2 ⟨8,true⟩ op 0 1) .checked,.ret 2]⟩

private abbrev Cases := List (List Nat × Result)

-- OATH_WASM_TOOLS=1 adds WABT and V8 on the same bytes and arguments.
-- Use a fresh instance per call and preserve all 64 bits across the JS ABI.
private def node := r#"
const [file, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
for (const input of inputs) {
  const {run, memory} = new WebAssembly.Instance(mod).exports;
  const args = input.split(',').map(BigInt);
  try {
    const n = BigInt.asUintN(64, run(...args));
    if (new Uint8Array(memory.buffer, 0, 16).some(x => x)) throw Error('unexpected stores');
    console.log('word ' + n);
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError) || e.message !== 'unreachable') throw e;
    const view = new DataView(memory.buffer);
    if (view.getUint32(12, true) !== 0) throw Error('reserved trap word');
    console.log('trap ' + view.getUint32(0, true));
  }
}
"#

private def tools (label : String) (bs : Bytes) (cases : Cases) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "entry.wasm"
    IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
    let wabt ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
    unless wabt.exitCode == 0 do throw (IO.userError s!"wasm-validate {label}: {wabt.stderr}")
    let args := cases.map fun (xs,_) => String.intercalate "," (xs.map toString)
    let v8 ← IO.Process.output {cmd := "node",args := #["-e",node,path.toString] ++ args.toArray}
    let expected := cases.map fun
      | (_,.returned n) => s!"word {n}\n"
      | (_,.trap k) => s!"trap {k+1}\n"
    unless v8.exitCode == 0 && v8.stdout == String.join expected do
      throw (IO.userError s!"V8 {label}: {v8.stderr} got {v8.stdout}, expected {expected}")

private def compareRuns (external : Bool) (label : String) (p : Program) (bs : Bytes) (cases : Cases) :
    IO Unit := do
  require s!"Wasm: {label} determinism and round trip"
    (check p bs && decide (decode bs = p.build) && (validate bs).isSome)
  for (xs,answer) in cases do
    require s!"BIR: {label} {xs}" (decide (source p xs = some answer))
    require s!"Wasm: {label} {xs}" (decide (target bs xs = some answer))
  if external then tools label bs cases

def tests : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let examples : List (String × Program × Cases) := [
    ("loops",loops,[([0],.returned 0),([3],.returned 6)]),
    ("recursive",recursive,[([0],.returned 37),([1],.returned 218)]),
    ("doubling",doubling,[([3],.returned 6),([2^63],.trap 0)]),
    ("division",signed .div,[([253,2],.returned 255),([128,255],.trap 0),([1,0],.trap 1)]),
    ("multiply",signed .mul,[([192,2],.returned 128),([64,2],.trap 0)])]
  for (label,p,cases) in examples do
    let some bs := Oath.Wasm.Structural.emit p | throw (IO.userError s!"emitting {label}")
    compareRuns external label p bs cases
  let linked : List (String × Cases) := [
    ("nested",[([3],.returned 3),([101],.trap 4)]),
    ("repeated",[([3],.returned 6)]),
    ("recede",[([3],.returned 1),([0],.trap 4)]),
    ("bisect",[([3],.returned 6)]),
    ("double",[([3],.returned 6),([2^64-1],.returned (2^64-2)),([2^62],.trap 0)]),
    ("helper",[([3],.returned 2)]),
    ("words/count",[([3],.returned 0),([8],.trap 2)]),
    ("words/left",[([3],.returned 0)]),
    ("words/parity",[([3],.returned 0)]),
    ("rise",[([3],.returned 4)]),
    ("remaining",[([3,3],.returned 54)])]
  for (label,cases) in linked do
    let input ← faultBytes label
    let some p := readProgram input | throw (IO.userError s!"reading {label}")
    let some bs := Oath.Wasm.Structural.compile input | throw (IO.userError s!"compiling {label}")
    compareRuns external label p bs cases
  require "Wasm: a view is outside the scalar calling convention"
    ((readProgram (← faultBytes "views/call")).isNone)
  require "Wasm: branch, trap code, recursive call and pc edits" (wrongBranch && wrongCode && noCall && wrongPC)
  let count := (examples.map (·.2.2.length)).sum + (linked.map (·.2.length)).sum
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked {examples.length + linked.length} Wasm modules ({linked.length} linked v33), {count} BIR outcomes{via}"

end Checks.Wasm.Structural
