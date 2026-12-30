import Checks.WasmHeap
import Checks.Aggregates

/- Blood 0.0.27, BIR v33. For heap.blood, keep the linked type table,
   Vec declaration and entry frame from `goals --safety --plan-out` as
   in Checks.Multisite.recordFrame. Each edited frame differs from the
   original in exactly one bounds byte. The UTF-8 frame is shared with
   Checks.Aggregates. The external engines receive the same bytes as
   the typed open machine. -/
namespace Checks.Wasm.Heap
open Oath.Wasm Oath.Wasm.Structural.Heap
set_option backward.match.sparseCases false

def sourceResult (g : Image) (ns : List Nat) : Option String := do
  let entry := Oath.Wasm.Structural.initial g.p ns
  let (.stop s exit,_) ← Arrays.drive g.p.code 500 entry | none
  match exit with
  | .returned (.word n) => return s!"word {n}"
  | .trap k .. =>
    let row ← Oath.BIR.Generic.fetch g.p.code (Oath.BIR.Generic.point s)
    return s!"trap {k+1} {row.origin.getD 0xffffffff} {s.id} 0"
  | _ => none

def targetResult (bs : Bytes) (ns : List Nat) : Option String := do
  let start ← startWith bs blank ns
  let t ← run banks 1000 start
  let mem ← t.store.memory
  guard (t.store.globals == start.store.globals)
  match t.control with
  | .returned [v] =>
    guard (v.ty == .i64 && !t.store.poisoned && mem.record 0 == some [0,0,0,0])
    return s!"word {v.bits}"
  | .trapped .unreachable =>
    let [k+1,o,f,0] ← mem.record 0 | none
    guard (t.trapOK 0 ⟨k,o,f⟩)
    return s!"trap {k+1} {o} {f} 0"
  | .trapped .memory =>
    guard (t.store.poisoned && mem.record 0 == some [0,0,0,0])
    return "oom"
  | _ => none

-- `choose` is banks. The adapter implements relocation and exceptions.
-- Separately track ownership so a missing free, stale old pointer, wrong
-- capacity or second live allocation cannot pass by returning a good word.
private def node := r#"
const [file, order, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
const A = 131072n, B = A + 65536n, end = 262144n;
const u64 = x => BigInt.asUintN(64, x);
const region = (p,k) => A <= p && p < end && p+k <= end;
function choose(op, old, cap, want) {
  if (op === 2) return 1n;
  const p = old === A ? B : A;
  return region(p,want) && p !== old && (p+want <= old || old+cap <= p) ? p : 0n;
}
class Exhausted extends Error {}
for (const input of inputs) {
  let live = null, calls = '';
  function service(op, ...args) {
    const [old,cap,want] = args.map(u64);
    if (op === 0 ? old || cap || live :
        !region(old,cap) || !live || old !== live[0] || cap !== live[1] || (op === 2 && want))
      throw Error('bad heap request');
    calls += op;
    const ptr = choose(op,old,cap,want);
    if (!ptr) throw new Exhausted();
    if (op === 1)
      ram.copyWithin(Number(ptr), Number(old), Number(old + (want < cap ? want : cap)));
    live = op === 2 ? null : [ptr,want];
    return ptr;
  }
  const heap = {alloc: service.bind(null,0), realloc: service.bind(null,1), free: service.bind(null,2)};
  const {run,memory} = new WebAssembly.Instance(mod,{heap}).exports;
  const ram = new Uint8Array(memory.buffer), view = new DataView(memory.buffer);
  const caller = ram.subarray(16,65536), stack = ram.subarray(Number(end));
  caller.fill(0xa5); stack.fill(0x5a);
  let answer;
  try {
    answer = 'word ' + u64(run(...(input ? input.split(',').map(BigInt) : [])));
    if (live) throw Error('unreleased vector');
  } catch (e) {
    if (e instanceof Exhausted) answer = 'oom';
    else if (e instanceof WebAssembly.RuntimeError && e.message === 'unreachable')
      answer = 'trap ' + [0,4,8,12].map(i => view.getUint32(i,true)).join(' ');
    else throw e;
  }
  if (!answer.startsWith('trap ') && ram.subarray(0,16).some(x => x)) throw Error('unexpected record');
  if (caller.some(x => x !== 0xa5) || stack.some(x => x !== 0x5a)) throw Error('changed reserved bytes');
  if (calls !== (answer === 'oom' ? (live ? '01' : '0') : order)) throw Error('service order: ' + calls);
  console.log(answer);
}
"#

abbrev Cases := List (List Nat × String)

private def tools (label order : String) (bs : Bytes) (cases : Cases) : IO Unit :=
    IO.FS.withTempDir fun dir => do
  let path := dir / "heap.wasm"
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let wabt ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  unless wabt.exitCode == 0 do throw (IO.userError s!"wasm-validate {label}: {wabt.stderr}")
  let params := cases.map fun (ns,_) => String.intercalate "," (ns.map toString)
  let v8 ← IO.Process.output {cmd := "node",args := #["-e",node,path.toString,order] ++ params.toArray}
  let expected := String.join (cases.map fun (_,out) => out ++ "\n")
  unless v8.exitCode == 0 && v8.stdout == expected do
    throw (IO.userError s!"V8 {label}: {v8.stderr} got {v8.stdout}, expected {expected}")

private def compareRuns (external : Bool) (label order : String) (g : Image) (cases : Cases) :
    IO Bytes := do
  let some bs := bytes g | throw (IO.userError s!"emitting {label}")
  require s!"heap {label}: byte binding" (check g bs && (validate bs).isSome)
  for (ns,expected) in cases do
    let src := sourceResult g ns
    let tgt := targetResult bs ns
    let expectedSource := if expected == "oom" then "word 2" else expected
    require s!"{label} {ns}: BIR {src}, Wasm {tgt}, expected {expected}"
      (src == some expectedSource && tgt == some expected)
  if external then tools label order bs cases
  return bs

private def readFrame (label : String) (data : Bytes) : IO Image := do
  let some b := Multisite.recordFrame data | throw (IO.userError s!"reading {label}")
  return ⟨⟨0,[],b.code⟩,1⟩

def tests : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let identity : Cases := [([0],"word 0"),([79],"word 79"),([255],"word 255")]
  let sizes : Cases := [([0],"word 0"),([1],"word 1"),([9],"word 2"),([65537],"oom"),([2^64-1],"oom")]
  -- The offsets are the single 0 -> 1 differences in the exported
  -- original.bir and edited.bir frames for BufSet, BufPop and BufGet.
  for (label,offset,cases) in [("edit",702,identity),("size",704,sizes),("survive",638,identity)] do
    let data ← faultBytes s!"wasm/heap-{label}"
    require s!"heap {label}: checked field" (data[offset]? == some 0)
    let g ← readFrame label data
    let optimized ← readFrame label (data.set offset 1)
    let guarded ← compareRuns external label "012" g cases
    let proved ← compareRuns external (label ++ " proved") "012" optimized cases
    require s!"heap {label}: removed check and different binding"
      (proved.length < guarded.length && !check g proved && !check optimized guarded)
  let some b := Aggregates.textFrame (← faultBytes "aggregates/text") |
    throw (IO.userError "reading text frame")
  let text : Image := ⟨⟨0,[],b.code⟩,1⟩
  let _ ← compareRuns external "UTF-8" "" text
    [([0],"word 98"),([1],"word 195"),([2],"word 169"),([3],"trap 4 14 0 0"),([2^64-1],"trap 4 14 0 0")]
  let byte := image [.strConst 0 [0,255],.literal 1 1,.guard (.strByte 2 0 1) .proved,.ret 2]
  let _ ← compareRuns external "proved byte" "" byte [([],"word 255")]
  for op in [Oath.BIR.Generic.Check.bufGet 2 0 1 8 false,.bufSet 0 1 1 8 false,.bufPop 2 0 8] do
    let _ ← compareRuns external "empty vector" "0" (bounds op) [([],"trap 4 4294967295 7 0")]
  require "heap service, ownership, access and mutation controls"
    (result && badGet && badSet && badPop && badByte && invalidated && broken && overlaps &&
      denied && changedLoad && changedStore && changedService)
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked Wasm heap: 4 v33 entries, 3 edited frames, UTF-8, service failures and exact traps{via}"

end Checks.Wasm.Heap
