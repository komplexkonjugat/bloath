import Checks.WasmWrappers
import Checks.WasmLinearTests

/- Blood 0.0.27 v33. wrappers-bir.hex is the untouched implementation
   link from --emit-bir on wrappers.query (BIR digest c78cb184).
   The wrapper for prime has a different denial site from the private
   call to prime in query. The second fixture uses a raw slice and two
   scalar slots on separate exports of the same link. -/
namespace Checks.Wasm.Wrappers
open Oath.Wasm Oath.Wasm.Structural.Wrappers
open Oath.Wasm.Structural.Linear (Image)
open Oath.BIR.Opt.Release (Arg)

private def key (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def observe (g : Image) (e : EntrySpec) (args : List Arg) : Option String := do
  guard (e.valid .web args)
  let (.stop s contract,_) ← Arrays.drive g.p.code 1000 (e.start args .contract) | none
  let (.stop f frozen,_) ← Arrays.drive g.p.code 1000 (e.start args .frozen) | none
  guard (s.id == f.id && s.frame.pc == f.frame.pc && s.frame.block == f.frame.block)
  match contract,frozen with
  | .returned (.word a),.returned (.word b) =>
    guard (a == b)
    return s!"word {a}"
  | .denied,.trap 4 o none =>
    guard (s.id == e.id && s.saved.isEmpty && originAt g s == o)
    return Linear.recordText 5 (o.getD 0xffffffff) e.id
  | .trap k o caller,.trap j p other =>
    guard (k == j && o == p && caller == other)
    return Linear.recordText (k+1) (o.getD 0xffffffff) (caller.getD s.id)
  | _,_ => none

private def target (g : Image) (bs name : Bytes) (ns : List Nat) (args : List Arg) : Option String := do
  let mem ← (← Linear.populate g args).fill 0 0xa5 16
  let t ← run 20000 (← startWith bs name mem ns)
  let after ← t.store.memory
  guard (after.pages == mem.pages && after.limit == mem.limit)
  for arg in args do
    if let .view base vs := arg then
      for (x,i) in vs.zipIdx do guard (after.load (base+4*i) 4 == some x)
  match t.control with
  | .returned [v] =>
    guard (v.ty == .i64 && !t.store.poisoned && after.record 0 == mem.record 0 &&
      t.store.globals == [Oath.Wasm.Structural.raw g.space.top])
    let siblingResult ← run 100 (← t.reuse [115] [])
    let .returned [x] := siblingResult.control | none
    guard (x.bits == 42)
    return s!"word {v.bits}"
  | .trapped .unreachable =>
    let [k+1,o,f,0] ← after.record 0 | none
    let e : Record := ⟨k,o,f⟩
    guard (t.trapOK 0 e && t.store.stores == (e.stores 0).reverse &&
      t.store.globals == [Oath.Wasm.Structural.raw 0] && (t.reuse [115] []).isNone &&
      (t.store.invoke [115] [] false).isNone)
    return Linear.recordText (k+1) o f
  | _ => none

private def node := r#"
const [file, floor, ...cases] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
const call = (ex, input) => {
  const [name, ...args] = input.split(',');
  return ex[name](...args.map(BigInt));
};
const trapped = e => e instanceof WebAssembly.RuntimeError && e.message === 'unreachable';
for (const input of cases) {
  const ex = new WebAssembly.Instance(mod).exports;
  if (ex.s() !== 42n) throw Error('unrelated sibling');
  const bytes = new Uint8Array(ex.memory.buffer, 0, Number(floor));
  bytes.fill(0xa5);
  const view = new DataView(ex.memory.buffer);
  view.setUint32(17, 7, true);
  const before = bytes.slice();
  const record = () => [0,4,8,12].map(i => view.getUint32(i,true)).join(' ');
  try {
    const n = call(ex, input);
    if (call(ex, input) !== n || ex.s() !== 42n || bytes.some((x,i) => x !== before[i]))
      throw Error('changed return or caller memory');
    console.log('word ' + BigInt.asUintN(64, n));
  } catch (e) {
    if (!trapped(e)) throw e;
    const first = record();
    for (const good of cases.slice(0,2)) {
      try { call(ex, good); throw Error('reused a poisoned instance'); }
      catch (err) { if (!trapped(err)) throw err; }
      if (first !== record()) throw Error('overwrote first fault');
    }
    if (bytes.some((x,i) => i >= 16 && x !== before[i])) throw Error('outside trap record');
    console.log('trap ' + first);
  }
}
"#

private def tools (label : String) (g : Image) (bs : Bytes) (cases : List (String × String)) :
    IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "exports.wasm"
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let check ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  unless check.exitCode == 0 do throw (IO.userError s!"wasm-validate {label}: {check.stderr}")
  let args := #["-e",node,path.toString,toString g.space.floor] ++ (cases.map Prod.fst).toArray
  let v8 ← IO.Process.output {cmd := "node",args}
  let expected := String.join (cases.map fun (_,out) => out ++ "\n")
  unless v8.exitCode == 0 && v8.stdout == expected do
    throw (IO.userError s!"V8 {label}: {v8.stderr} got {v8.stdout}, expected {expected}")

private def encodeCase (name : String) (ns : List Nat) := String.intercalate "," (name::ns.map toString)

private def compareRuns (external : Bool) (label first second : String)
    (cases : List (String × List Arg × String)) (invalid : List (String × List Nat)) : IO Unit := do
  let src ← faultBytes label
  let names := [(0,key first),(1,key second)]
  let some image := Oath.BIR.Generic.V31.decodeModule src | throw (IO.userError s!"v33 {label}")
  let some g := Oath.Wasm.Structural.Linear.readProgram src | throw (IO.userError s!"read {label}")
  let some es := names.mapM (Oath.BIR.Opt.Release.exportAt image) | throw (IO.userError s!"ABI {label}")
  let some bs := compile src names [sibling] | throw (IO.userError s!"compile {label}")
  let some m := validate bs | throw (IO.userError s!"validate {label}")
  let b := table g 1 es
  require s!"{label} final module" (check g es [sibling] bs && decide (build g es [sibling] = some m) &&
    b.calls.length == 1 && (Linear.edit sibling.bytes [] bs).isSome && m.exported [115] == some 0)
  for e in es do
    let some entry := m.entry e.symbol | throw (IO.userError "missing export")
    require s!"{label} closure {e.id}" (entry.root == b.root e && entry.valid m e.symbol &&
      contains entry.members b.handler && !(contains entry.members 0) &&
      contains entry.members 2 == (e.id == 0))
  let mut inputs := []
  for (name,args,out) in cases do
    let some e := es.find? (·.symbol == key name) | throw (IO.userError name)
    let ns := Linear.abi args
    let srcOut := observe g e args
    let got := target g bs e.symbol ns args
    require s!"{name} {ns}: BIR {srcOut}, Wasm {got}, expected {out}" (srcOut == some out && got == srcOut)
    inputs := (encodeCase name ns,out)::inputs
  for (name,ns) in invalid do
    let some e := es.find? (·.symbol == key name) | throw (IO.userError name)
    let out := Linear.recordText 5 0xffffffff e.id
    require s!"{name} invalid {ns}" (target g bs e.symbol ns [] == some out)
    inputs := (encodeCase name ns,out)::inputs
  if external then tools label g bs inputs.reverse

def tests : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  -- The first two calls are valid, one per export. Retry both after
  -- every trap on the same live instance without a host-side latch.
  compareRuns external "wasm/wrappers" "query" "prime" [
    ("query",[.word 47],"word 1"),("prime",[.word 25],"word 0"),
    ("prime",[.word 2],"word 1"),("query",[.word 48],"word 0"),
    ("prime",[.word 49],"trap 5 0 1 0"),("query",[.word 100],"trap 5 0 0 0"),
    ("query",[.word 49],"trap 5 3 0 0")]
    [("query",[2^32]),("prime",[2^64-1])]
  compareRuns external "views/call" "call" "mid" [
    ("call",[.view 0 []],"word 1"),("mid",[.word 3,.word 7],"word 3"),
    ("call",[.view 17 [7]],"word 0"),("mid",[.word 7,.word 7],"trap 5 0 1 0")]
    [("mid",[0,2^32]),("call",[0,1]),("call",[12,1]),("call",[16,2^32]),
     ("call",[2^32-4,1]),("call",[2^64-4,1]),("call",[65533,1])]
  require "Wasm wrapper refusals" (result && bypass && recordEdit 6 9 7 && recordEdit 5 8 7 &&
    recordEdit 5 9 6 && shifted && displaced && handlerEdit && poisonEdit)
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked Wasm wrappers: two v33 links, checked exports, sibling, exact records and poisoning{via}"

end Checks.Wasm.Wrappers
