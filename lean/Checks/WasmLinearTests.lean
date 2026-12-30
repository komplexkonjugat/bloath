import Checks.WasmLinear

/- The two wasm/ links are the unmodified Blood 0.0.27 v33 distribution
   inputs for sieve and lower, hex encoded like the other linked cases.
   Both interpreters run the actual decoded program. Optional external
   checks consume the very same byte strings in WABT and Node V8. -/
namespace Checks.Wasm.Linear
open Oath.Wasm Oath.Wasm.Structural.Linear
open Oath.BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false

abbrev Call := List Arg

def abi (args : Call) : List Nat :=
  args.map (fun | .word x => x | .view base _ => base) ++
  args.filterMap (fun | .view _ xs => some xs.length | _ => none)

def populate (g : Image) (args : Call) : Option Memory := do
  let mem ← Memory.allocate ⟨g.space.pages,some g.space.pages⟩
  args.foldlM (fun m arg => do
    match arg with
    | .word _ => return m
    | .view base vs =>
      guard (mapped g.space base vs.length)
      vs.zipIdx.foldlM (fun m (x,i) => m.store (base+4*i) 4 x) m) mem

def recordText (code origin id : Nat) := s!"trap {code} {origin} {id} 0"

def sourceResult (g : Image) (args : Call) : Option String := do
  let data := args.map Arg.datum
  let entry := initial g fun | .reg _ => none | .slot i => lookup data i
  let (.stop s exit,_) ← Arrays.drive g.p.code 1000 entry | none
  match exit with
  | .returned (.word n) => return s!"word {n}"
  | .trap k .. =>
    let row ← Oath.BIR.Generic.fetch g.p.code (Oath.BIR.Generic.point s)
    return recordText (k+1) (row.origin.getD 0xffffffff) s.id
  | _ => none

def targetResult (g : Image) (bs : Bytes) (args : Call) : Option String := do
  let mem ← populate g args
  let t ← run 20000 (← startWith bs mem (abi args))
  let after ← t.store.memory
  for arg in args do
    if let .view base vs := arg then
      for (x,i) in vs.zipIdx do guard (after.load (base+4*i) 4 == some x)
  match t.control with
  | .returned [v] =>
    guard (t.store.globals == [Oath.Wasm.Structural.raw g.space.top] && v.ty == .i64 &&
      after.record 0 == some [0,0,0,0])
    return s!"word {v.bits}"
  | .trapped .unreachable =>
    let [k+1,o,f,0] ← after.record 0 | none
    guard (t.trapOK 0 ⟨k,o,f⟩)
    return recordText (k+1) o f
  | _ => none

private def node := r#"
const [file, floor, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
for (const input of inputs) {
  const {run, memory} = new WebAssembly.Instance(mod).exports;
  const [values, ...arrays] = input.split(';');
  const args = values ? values.split(',').map(BigInt) : [];
  const view = new DataView(memory.buffer);
  const caller = new Uint8Array(memory.buffer, 16, Number(floor) - 16);
  caller.fill(0xa5);
  for (const array of arrays) {
    const [base, ...xs] = array.split(',').map(Number);
    xs.forEach((x,i) => view.setUint32(base + 4*i, x, true));
  }
  const before = caller.slice();
  try {
    const n = BigInt.asUintN(64, run(...args));
    if (run(...args) !== BigInt.asIntN(64, n)) throw Error('different result on reuse');
    if (new Uint8Array(memory.buffer, 0, 16).some(x => x)) throw Error('trap bytes on return');
    console.log('word ' + n);
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError) || e.message !== 'unreachable') throw e;
    console.log('trap ' + [0,4,8,12].map(i => view.getUint32(i,true)).join(' '));
  }
  if (caller.some((x,i) => x !== before[i])) throw Error('changed caller bytes');
}
"#

private def csv (xs : List Nat) := String.intercalate "," (xs.map toString)

private def encodeArgs (args : Call) :=
  String.intercalate ";" (csv (abi args)::args.filterMap fun
    | .view base xs => some (csv (base::xs))
    | .word _ => none)

private def tools (label : String) (g : Image) (bs : Bytes) (cases : List (String × String)) :
    IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "linear.wasm"
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let wabt ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  unless wabt.exitCode == 0 do throw (IO.userError s!"wasm-validate {label}: {wabt.stderr}")
  let args := #["-e",node,path.toString,toString g.space.floor] ++ (cases.map Prod.fst).toArray
  let v8 ← IO.Process.output {cmd := "node",args}
  let expected := String.join (cases.map fun (_,out) => out ++ "\n")
  unless v8.exitCode == 0 && v8.stdout == expected do
    throw (IO.userError s!"V8 {label}: {v8.stderr} got {v8.stdout}, expected {expected}")

private def compareRuns (external : Bool) (label : String) (g : Image) (bs : Bytes)
    (cases : List (Call × String)) (invalid : List (List Nat) := []) : IO Unit := do
  require s!"Wasm linear: {label} round trip"
    (check g bs && decide (validate bs = g.build) && (decode bs).isSome)
  for (args,out) in cases do
    let source := sourceResult g args
    let target := targetResult g bs args
    require s!"{label} {abi args}: BIR {source}, Wasm {target}, expected {out}"
      (source == some out && target == source)
  for ns in invalid do
    let some mem := populate g [] | throw (IO.userError "memory allocation")
    let some start := startWith bs mem ns | throw (IO.userError "invalid test signature")
    let some t := run 1000 start | throw (IO.userError "missing descriptor refusal")
    require s!"{label} invalid descriptor {ns} before frame allocation"
      ((t.control matches .trapped .unreachable) && t.store.stores.isEmpty &&
        t.store.globals == start.store.globals)
  if external then
    tools label g bs ((cases.map fun (args,out) => (encodeArgs args,out)) ++
      invalid.map fun ns => (csv ns,"trap 0 0 0 0"))

def tests : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let mixed := fun i => [Arg.view 17 [8,5],.word i,.view 64 [9,5],.word 17]
  let linked : List (String × List (Call × String)) := [
    ("owned/cells",[([.word 3],"word 1"),([.word 4],"trap 4 4 0 0"),([.word 2],"trap 4 13 0 0")]),
    ("owned/nest",[([.word 2],"word 1"),([.word 3],"trap 4 20 0 0")]),
    ("views/read",[([.view 0 []],"trap 4 1 0 0"),([.view 16 [9]],"word 1")]),
    ("views/mixed",[(mixed 0,"word 17"),(mixed 1,"word 8"),(mixed 2,"word 2")]),
    ("views/call",[([.view 0 []],"word 1"),([.view 17 [2,3]],"word 0")]),
    ("aggregates/fields",[([.word 42],"word 59")]),
    ("aggregates/payload",[([.word 37],"word 37")]),
    ("scalar_move",[([.word 9],"word 9"),([.word 0],"trap 5 0 0 0")]),
    ("recede_move",[([.word 4],"word 1")]),
    ("wasm/lower",[([.view 17 [0,1,1,2,2,3],.word 2],"word 3"),([.view 0 [],.word 2],"word 0")]),
    ("wasm/sieve",[([.word 9],"word 4")])]
  for (label,cases) in linked do
    let src ← faultBytes label
    let some g := readProgram src | throw (IO.userError s!"reading {label}")
    let some bs := compile src | throw (IO.userError s!"compiling {label}")
    let invalid := match label with
      | "wasm/lower" => [[16,2,536870912],[2^32-4,2,1],[0,2,1],[16,2,2^32],[12,2,1],[65533,2,1]]
      | "views/mixed" => [[16,0,64,17,1,2]]
      | _ => []
    compareRuns external label g bs cases invalid
  for (label,g) in [("array literal",cells),("caller and callee",nested 32)] do
    let some bs := Oath.Wasm.Structural.Linear.emit g | throw (IO.userError s!"emitting {label}")
    compareRuns external label g bs [([],"word 11")]
  require "linear memory mutation controls"
    (tiny && loadOffset && storeOffset && stride && width && wrongShape && overlap && descriptorCases)
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked Wasm linear memory: {linked.length} linked v33 inputs, array literal, nested frames and descriptor refusals{via}"

end Checks.Wasm.Linear
