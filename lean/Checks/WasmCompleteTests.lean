import Checks.WasmComplete
import Checks.WasmLinearTests
import Oath.BIR.Pin

/- Blood 0.0.27. complete.bir.gz contains the entire unmodified v33
   Library link supplied to safety_image by `goals complete.blood
   complete.examples --safety`, including the runtime. The subject
   digest below pins that input. The open safety review is not evidence
   for any of the programs; the tests run the two BIR modes directly.

   For plain, build the function alone with @export("plain") and a
   matching FFI declaration, --release --emit cdylib --lto thin
   --target wasm32-unknown-unknown. Keep its original framed body.
   The second sibling also exercises a padded length and a block. -/
namespace Checks.Wasm.Complete
open Oath.Wasm Oath.Wasm.Structural.Complete
open Oath.BIR.Opt.Release (Arg)
open Oath.BIR.Generic (Code Config FP)
set_option backward.match.sparseCases false

private def key (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def plain : Oath.Wasm.Structural.Wrappers.Sibling :=
  ⟨some (key "plain"),Oath.Wasm.Structural.signatureOf 0,[4,0,0x42,42,11]⟩

private def roots : Selection :=
  {functions := [(1,key "report"),(937,key "countdown"),(2,key "bump"),(3,key "lane"),
                 (4,key "pair"),(9,key "sum")]
   traces := [(.heap,5,key "buffer"),(.heap,6,key "text"),
              (.registers,7,key "quiet"),(.registers,8,key "weight")]
   others := [plain,padded]}

private def fixture : IO Bytes := do
  let proc ← IO.Process.spawn {
    cmd := "gzip",args := #["-dc","Checks/wasm/complete.bir.gz"],stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  let status ← proc.wait
  require "complete v33 subject" (status == 0 && Oath.BIR.Pin.hex (Oath.sha256 data) ==
    "90081aa33dc7359ac6627a08e6a386c268540d13134359dd4f3be5d97b940352")
  return data.data.toList.map UInt8.toNat

-- Fix the arithmetic reply in both machines for this particular input.
-- Check the production rules at the arithmetic instruction. Bitcasts,
-- copies, stores and final results never get a payload substitution.
private def quietBits := 0x7fc00123

private def wide (code : Code) : Config → Option Config
  | (.stop ..,_) => none
  | (.run s,w) => do
    let row ← Oath.BIR.Generic.fetch code (Oath.BIR.Generic.point s)
    if let .fp d op := row.action then
      if op.arithmetic == some .f32 && op.eval s == some FP.f32.nan then
        guard (quietBits < 2^32 && FP.f32.nan ≤ FP.f32.mag quietBits)
        return (.run (s.write d (.word quietBits) op.kill),w)
    Multisite.tick code (.run s,w)

private def source (code : Code) : Nat → Config → Option Config
  | 0,_ => none
  | _+1,(.stop s v,w) => some (.stop s v,w)
  | n+1,i => (wide code i).bind (source code n)

private def observe (p : Bundle) (e : Oath.Wasm.Structural.Wrappers.EntrySpec)
    (args : List Arg) : Option String := do
  guard (e.valid .web args)
  let (.stop s c,_) ← source p.cfg.p.code 1000 (e.start args .contract) | none
  let (.stop t f,_) ← source p.cfg.p.code 1000 (e.start args .frozen) | none
  guard (Oath.BIR.Generic.point s == Oath.BIR.Generic.point t)
  match c,f with
  | .returned (.word a),.returned (.word b) =>
    guard (a == b)
    return s!"word {a}"
  | .denied,.trap 4 o none =>
    guard (s.id == e.id && s.saved.isEmpty && Oath.Wasm.Structural.Wrappers.originAt p.cfg s == o)
    return Linear.recordText 5 (o.getD 0xffffffff) e.id
  | .trap k o caller,.trap j q other =>
    guard (k == j && o == q && caller == other)
    return Linear.recordText (k+1) (o.getD 0xffffffff) (caller.getD s.id)
  | _,_ => none

private def machine (host : Oath.Wasm.Structural.Heap.Service) : Nat → State → Option State
  | 0,_ => none
  | n+1,s => do
    if s.stopped then return s
    let next ← match issue s with
      | some plan@(.produce _ .f32 .f32 x) =>
        plan.answer s.control (if x == FP.f32.nan && !s.control.requirements .f32 0 then
          .payload quietBits else .usual)
      | some plan => plan.answer s.control .usual
      | none => Oath.Wasm.Structural.Heap.resume host s
    machine host n next

private def target (p : Bundle) (bs symbol : Bytes) (ns : List Nat) (args : List Arg)
    (exhaust : Bool := false) : Option String := do
  let mem ← (← Linear.populate p.cfg args).fill 0 0xa5 16
  let first ← startWith bs symbol mem ns
  let host := fun q => if exhaust then some 0 else Oath.Wasm.Structural.Heap.banks q
  let t ← machine host 20000 first
  let after ← t.store.memory
  guard (mem.pages == after.pages && mem.limit == after.limit)
  for arg in args do
    if let .view base vs := arg then
      for (x,i) in vs.zipIdx do guard (after.load (base+4*i) 4 == some x)
  match t.control with
  | .returned [v] =>
    guard (!t.store.poisoned && v.ty == .i64 && after.record 0 == mem.record 0 &&
      t.store.globals == first.store.globals)
    return s!"word {v.bits}"
  | .trapped .unreachable =>
    let [k+1,o,f,0] ← after.record 0 | none
    let r : Record := ⟨k,o,f⟩
    guard (t.trapOK 0 r && t.store.stores == (r.stores 0).reverse &&
      t.store.globals == [Oath.Wasm.Structural.raw 0] &&
      (invoke t.store (key "plain") []).isNone)
    return Linear.recordText (k+1) o f
  | .trapped .memory =>
    guard (exhaust && t.store.poisoned && after.record 0 == mem.record 0)
    return "oom"
  | _ => none

private def node := r#"
const [file, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
const u64 = n => BigInt.asUintN(64, n);
const trapped = e => e instanceof WebAssembly.RuntimeError && e.message === 'unreachable';
class Exhausted extends Error {}
for (const input of inputs) {
  const [name, ...args] = input.split(',');
  const deny = name === 'oom';
  const A = 131072n, B = A + 65536n;
  let live = null, calls = '';
  function service(op, ...args) {
    const [old,cap,want] = args.map(u64);
    if (op === 0 ? old || cap || live :
        !live || old !== live[0] || cap !== live[1] || (op === 2 && want))
      throw Error('bad service request');
    calls += op;
    if (deny || want > 65536n) throw new Exhausted();
    if (op === 2) { live = null; return 1n; }
    const ptr = old === A ? B : A;
    if (op === 1)
      ram.copyWithin(Number(ptr), Number(old), Number(old + (want < cap ? want : cap)));
    live = [ptr,want];
    return ptr;
  }
  const heap = {alloc: service.bind(null,0), realloc: service.bind(null,1), free: service.bind(null,2)};
  const ex = new WebAssembly.Instance(mod,{heap}).exports;
  if (ex.plain() !== 42n || ex.s() !== 43n) throw Error('sibling');
  const ram = new Uint8Array(ex.memory.buffer), view = new DataView(ex.memory.buffer);
  const caller = ram.subarray(0,65536);
  caller.fill(0xa5);
  view.setUint32(17, 7, true); view.setUint32(21, 0xdeadbeef, true);
  const before = caller.slice();
  const record = () => [0,4,8,12].map(i => view.getUint32(i,true)).join(' ');
  let answer;
  try {
    const value = ex[deny ? 'buffer' : name](...args.map(BigInt));
    if (live || ex.plain() !== 42n || ex.s() !== 43n) throw Error('cleanup');
    answer = 'word ' + u64(value);
  } catch (e) {
    if (e instanceof Exhausted && deny) answer = 'oom';
    else {
      if (!trapped(e)) throw e;
      const first = record();
      for (const retry of [() => ex.report(3n), () => ex.buffer(1n), () => ex.quiet(1n)]) {
        try { retry(); throw Error('reentered after trap'); }
        catch (err) { if (!trapped(err)) throw err; }
        if (record() !== first) throw Error('changed trap');
      }
      answer = 'trap ' + first;
    }
  }
  const skip = answer.startsWith('trap ') ? 16 : 0;
  if (caller.some((x,i) => i >= skip && x !== before[i])) throw Error('caller memory');
  const order = deny ? '0' : name === 'buffer' && skip === 0 ? '012' : '';
  if (calls !== order) throw Error('service calls: ' + calls);
  console.log(answer);
}
"#

private def tools (bs : Bytes) (cases : List (String × String)) : IO Unit :=
    IO.FS.withTempDir fun dir => do
  let path := dir / "complete.wasm"
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let wabt ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  unless wabt.exitCode == 0 do throw (IO.userError s!"wasm-validate: {wabt.stderr}")
  let args := #["-e",node,path.toString] ++ (cases.map Prod.fst).toArray
  let v8 ← IO.Process.output {cmd := "node",args}
  let expected := String.join (cases.map fun (_,out) => out ++ "\n")
  unless v8.exitCode == 0 && v8.stdout == expected do
    throw (IO.userError s!"V8: {v8.stderr} got {v8.stdout}, expected {expected}")

private def cases : List (String × List Arg × String) := [
  ("report",[.word 4],"word 7"),("report",[.word 0],"trap 5 3 1 0"),
  ("report",[.word 93],"trap 5 0 1 0"),("countdown",[.word 0],"trap 5 0 937 0"),
  ("countdown",[.word 3],"word 7"),("sum",[.word 11,.word 12],"word 23"),
  ("sum",[.word 255,.word 1],"trap 1 0 9 0"),
  ("lane",[.view 17 [7,0xdeadbeef],.word 1],"word 3735928559"),
  ("lane",[.view 0 [],.word 0],"word 0"),
  ("bump",[.word 1],"word 37"),("bump",[.word 3],"trap 4 4 2 0"),
  ("pair",[.word 2],"word 4"),("pair",[.word 29],"word 29"),
  ("buffer",[.word 77],"word 77"),("text",[.word 1],"word 195"),
  ("text",[.word 2],"word 168"),("text",[.word 6],"trap 4 2 6 0"),
  ("quiet",[.word Float.s32],s!"word {quietBits}"),
  ("quiet",[.word 0x80000000],"word 2147483648"),
  ("weight",[.word 0x4000000000000000,.word 0xbfe0000000000000],s!"word {0x4000000000000000}")]

private def encode (name : String) (ns : List Nat) := String.intercalate "," (name::ns.map toString)

def tests : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let src ← fixture
  let some p := readProgram src roots | throw (IO.userError "complete v33 selection")
  let some bs := compile src roots | throw (IO.userError "complete Wasm emission")
  let some m := validate bs | throw (IO.userError "complete Wasm validation")
  let es := p.entries ++ p.leaves.map (·.entry)
  let code := p.cfg.p.code
  require "complete linked roots, frames, inferred bounds, heap drop and SIMD"
    (accept src roots bs && p.table.calls.length == 2 && p.cfg.p.functions.length == 6 &&
     !p.cfg.p.functions.any (·.id == 10) && es.length == 10 && p.table.handler == 5 &&
     code.any (fun (k,i) => k.definition == 3 && (i.action matches .guard _ .proved)) &&
     code.any (fun (k,i) => k.definition == 5 && (i.action matches .drop _)) &&
     code.any (fun (k,i) => k.definition == 8 && (i.action matches .simd ..)) &&
     es.all (fun e => (m.exported e.symbol).isSome) &&
     (Linear.edit (plain.bytes ++ padded.bytes) [] bs).isSome &&
     m.exported (key "plain") == some 3 && m.exported [115] == some 4 &&
     target p bs (key "plain") [] [] == some "word 42" && target p bs [115] [] [] == some "word 43")
  let mut runs := []
  for (name,args,expected) in cases do
    let some e := es.find? (·.symbol == key name) | throw (IO.userError name)
    let ns := Linear.abi args
    let bir := observe p e args
    let got := target p bs e.symbol ns args
    require s!"{name} {ns}: BIR {bir}, Wasm {got}, expected {expected}" (bir == some expected && got == bir)
    runs := (encode name ns,expected)::runs
  for (name,ns) in [("report",[256]),("lane",[0,0,1]),("lane",[16,1,2^32]),
      ("buffer",[256]),("quiet",[2^32])] do
    let some e := es.find? (·.symbol == key name) | throw (IO.userError name)
    let out := Linear.recordText 5 0xffffffff e.id
    require s!"{name} invalid {ns}" (target p bs e.symbol ns [] == some out)
    runs := (encode name ns,out)::runs
  require "allocation refusal" (target p bs (key "buffer") [77] [] true == some "oom")
  require "unified structural Wasm mutation controls" (controls.all id)
  runs := ("oom,77","oom")::runs
  if external then tools bs runs.reverse
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked unified Wasm: {es.length} v33 roots, {bs.length} bytes, {runs.length} cases, {controls.length} mutations{via}"

end Checks.Wasm.Complete
