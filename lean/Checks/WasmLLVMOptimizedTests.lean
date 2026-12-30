import Checks.WasmLLVMOptimized
import Checks.Arrays
import Checks.Translator
import Oath.BIR.Pin

/- Blood 0.0.27, LLVM 21. In a copy of Checks/wasm/optimized run
     blood build . --emit cdylib --target wasm32-unknown-unknown
       --release --opt 3 --lto thin
   release.hex starts with the entire stock module. The other lines are
   export name and v33 single-export release link (safety_link on the
   release target program). The capture build produced the same Wasm.
   No BIR promotions. The physical ID and stack range below come from
   the consumer's baseline. The candidate must satisfy them unchanged. -/
namespace Checks.Wasm.Optimized
open Oath.Wasm Oath.Wasm.LLVM.Optimized
open Oath.Wasm.LLVM (ABI Target hints)
open Oath.BIR.Opt.Release (Arg)
open Oath.BIR.Generic (FP)
set_option backward.match.sparseCases false

private def key (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def raw (s : String) : IO Bytes := do
  return (← unhex s).data.toList.map UInt8.toNat

private abbrev Units := List (String × Subject)

private def fixture : IO (Bytes × Units) := do
  let data ← IO.FS.readFile "Checks/wasm/optimized/release.hex"
  require "LLVM call and SIMD capture" (Oath.BIR.Pin.hex (Oath.sha256 data.toUTF8) ==
    "c35fe90af779650d92027861005267ac94ed34a8dc25191ce854377fc64cfc5d")
  let first::rows := data.trimAscii.toString.splitOn "\n" | throw (IO.userError "empty release")
  let units ← rows.mapM fun row => do
    let [name,bytes] := row.splitOn " " | throw (IO.userError "release link")
    let b ← raw bytes
    let t : Target := if name == "branch" then
      ⟨key name,806706101,key "__blood_last_trap_ptr",1050312⟩ else {symbol := key name}
    let policy : Option Policy := match name with
      | "branch" => some {owner := 1}
      | "bulk" => some {stack := ⟨1048064,1048576⟩}
      | _ => none
    return (name,Subject.mk t ⟨b,b,[]⟩ policy)
  return (← raw first,units)

private def find (units : Units) (name : String) : IO Subject := do
  let some u := units.lookup name | throw (IO.userError name)
  return u

private def recheck (j : Job) (bs : Bytes) : IO Bool := do
  let some h := hints j.targets bs | throw (IO.userError "regenerating optimized sidecar")
  return j.check bs h

private def machine (u : Subject) (s t : State) : Option String := do
  let mem ← t.store.memory
  let before ← s.store.memory
  guard (t.store.globals == s.store.globals && before.read 1048063 == mem.read 1048063 &&
    before.read 1048576 == mem.read 1048576)
  match t.control with
  | .returned [v] =>
    guard (!t.store.poisoned)
    return toString v.bits
  | .trapped .unreachable =>
    guard (t.store.poisoned && (t.reuse u.target.symbol []).isNone &&
      (t.store.invoke u.target.symbol [] true).isNone)
    let [k,o,f,r] ← mem.record u.target.base | none
    guard (mem.load (u.target.base+16) 4 == some 2)
    return s!"trap {k} {o} {f} {r}"
  | _ => none

private def source (u : Subject) (bs : Bytes) (ns : List Nat) : Option (State × String) := do
  let m ← Oath.BIR.Generic.V31.decodeModule u.release.original
  let scale := u.target.symbol == key "scale_probe"
  -- The unrolled negative runs two turns then its tail. These three
  -- words, including a NaN, are present in the stock data segment. Its
  -- float slice is outside Release.parameter. Bind the decoded slots
  -- directly for this differential observation only.
  let e ← if scale then do
      let [f] := m.frames.filter (·.fn.id == m.entry) | none
      let [xs,gain] := f.fn.params | none
      let some ⟨.slice,.float 32⟩ := Oath.BIR.Generic.Entry.parameter m f.fn xs | none
      let some ⟨.value,.float 32⟩ := Oath.BIR.Generic.Entry.parameter m f.fn gain | none
      some (Oath.BIR.Opt.Release.Export.mk m.entry u.target.symbol [(xs.slot,.view none),(gain.slot,.word 32)])
    else Oath.BIR.Opt.Release.exportAt m (m.entry,u.target.symbol)
  let args := if scale then [Arg.view 1048584 [0,0xfffffff4,0],.word 0x3f800000] else ns.map Arg.word
  guard (e.valid .web args)
  let s ← if scale then start bs u.target.symbol [word .i32 1048584,word .i32 3,word .f32 0x3f800000]
    else do (← ABI.bind m u.target.symbol).invoke bs args
  let go := fun mode => Arrays.drive m.image.code bs.length (e.start args mode)
  let (.stop a x,_) ← go .contract | none
  let (.stop b y,_) ← go .frozen | none
  match x,y with
  | .returned (.word v),.returned (.word z) =>
    guard (v == z && a.id == e.id && b.id == e.id && a.saved.isEmpty && b.saved.isEmpty)
    return (s,toString v)
  | .trap k o i,.trap l r j =>
    guard (k == l && o == r && i.getD a.id == 1 && j.getD b.id == 1)
    return (s,s!"trap {k+1} {o.getD 0xffffffff} {u.target.physical} 0")
  | _,_ => none

private def signaling := 0x7f800123
private def one := 0x3f800000

private def cases : List (String × List Nat) := [
  ("branch",[0]),("branch",[1]),("branch",[4]),("branch",[6]),("branch",[7]),("branch",[255]),
  ("bulk",[0]),("bulk",[3]),("bulk",[7]),("bulk",[255]),
  ("product",[one,0x80000000]),("product",[0x3f000000,3]),("product",[signaling,one]),
  ("product",[0x7f800000,0]),("score",[0x40400000,0x3fc00000]),("score",[one,one]),
  ("score",[0,0xbf800000]),("score",[0x80000000,one]),("score",[signaling,one]),
  ("score",[0x7f800000,0]),("neutral",[signaling]),("scale_probe",[1048584,3,1])]

private def node := r#"
const [file, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
for (const input of inputs) {
  const [name, ...words] = input.split(',');
  const ex = new WebAssembly.Instance(mod).exports;
  const view = new DataView(ex.memory.buffer);
  const boundary = view.getUint8(1048576);
  try {
    const r = ex[name](...words.map(Number));
    if (name === 'scale_probe' && !Object.is(r,0)) throw new Error('tail');
    console.log(r >>> 0);
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError && e.message === 'unreachable')) throw e;
    const p = ex.__blood_last_trap_ptr();
    if (p !== 1050312 || view.getUint32(p+16,true) !== 2) throw new Error('retirement');
    console.log('trap ' + [0,4,8,12].map(i => view.getUint32(p+i,true)).join(' '));
  }
  if (view.getUint8(1048063) || view.getUint8(1048576) !== boundary) throw new Error('stack');
}
"#

private def validateFile (path : System.FilePath) (bs : Bytes) : IO Unit := do
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let r ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  require s!"WABT validation {path}: {r.stderr}" (r.exitCode == 0)

-- Replay the engine's exact scalar payload through the reinterpret and
-- return. All other results must match the canonical execution bitwise.
private def compareEngine (engine name : String) (s : State) (expected actual : String) : IO Unit := do
  if name == "product" && expected == toString FP.f32.nan then
    let some v := actual.toNat? | throw (IO.userError actual)
    let some t := drive [.usual,.usual,.usual,.usual,.payload v] s
      | throw (IO.userError s!"{engine} invalid scalar payload {actual}")
    let some ⟨_,_,.returned [r]⟩ := run 2 t | throw (IO.userError "scalar return")
    require s!"{engine} scalar payload" (r.bits == v)
  else require s!"{engine} {name}: {actual}, expected {expected}" (actual == expected)

private def wabt (path : System.FilePath) (name : String) (ns : List Nat) (s : State)
    (expected : String) : IO Unit := do
  let args := if name == "scale_probe" then ["-a","i32:1048584","-a","i32:3","-a","f32:1"]
    else ns.flatMap fun i => ["-a",s!"i32:{i}"]
  let trap := expected.startsWith "trap "
  let r ← IO.Process.output {cmd := "wasm-interp",args := #[path.toString,"-r",name] ++ args.toArray ++
    if trap then #["--trace"] else #[]}
  let out := r.stdout.trimAscii.toString
  require s!"WABT {name}: {r.stderr}" (r.exitCode == 0)
  if trap then
    let stores := (out.splitOn "\n").filterMap fun line => (line.splitOn " | i32.store ")[1]?
    let want := ((expected.splitOn " ").drop 1 ++ ["2"]).zipIdx.map fun (v,i) =>
      s!"$0:0+${1050312+4*i}, {v}"
    require "WABT nested trap and retirement" (stores == want && out.endsWith "=> error: unreachable executed")
  else if name == "scale_probe" then
    require "WABT tail" (expected == "0" && out.endsWith "=> f32:0.000000")
  else
    let [_,v] := out.splitOn "=> i32:" | throw (IO.userError out)
    compareEngine "WABT" name s expected v

private def differential (dir : System.FilePath) (external : Bool) (bs : Bytes) (units : Units) :
    IO Unit := do
  let path := dir / "release.wasm"
  if external then validateFile path bs
  let mut inputs := #[]
  let mut answers := []
  for (name,ns) in cases do
    let u ← find units name
    let some (s,bir) := source u bs ns | throw (IO.userError s!"BIR {name} {ns}")
    let some got := (run bs.length s).bind (machine u s) | throw (IO.userError s!"Wasm {name}")
    if name == "neutral" then
      require "neutral retains signaling NaN" (got == toString signaling && bir == toString FP.f32.nan &&
        !permits .f32 .f32 FP.f32.nan signaling)
    else require s!"{name} {ns}: BIR {bir}, Wasm {got}" (bir == got)
    if name == "score" && ns == [signaling,one] then
      let a := Oath.Wasm.pack 32 [0x7fc00001,0xffc00002,0x7fc00003,0xffc00004]
      let b := Oath.Wasm.pack 32 [0xffc00005,0x7fc00006,0xffc00007,0x7fc00008]
      let bad := Oath.Wasm.pack 32 [0xffc00005,0x7fc00006,signaling,0x7fc00008]
      let some t := drive (List.replicate 5 .usual ++ [.payload a]) s | throw (IO.userError "vector add")
      require "independent lane choices and exact mask" ((drive [.payload bad] t).isNone &&
        ((drive [.payload b] t).bind (run 32) |>.bind (machine u s)) == some "0")
    if external then wabt path name ns s got
    inputs := inputs.push (String.intercalate "," (name::ns.map toString))
    answers := (name,s,got)::answers
  if external then
    let r ← IO.Process.output {cmd := "node",args := #["-e",node,path.toString] ++ inputs}
    let lines := r.stdout.trimAscii.toString.splitOn "\n"
    require s!"V8: {r.stderr}" (r.exitCode == 0 && lines.length == cases.length)
    for ((name,s,bits),line) in answers.reverse.zip lines do
      compareEngine "V8" name s bits line

-- Each edit is one byte in a valid module. Check correspondence directly
-- as well as the batch: changes inside unselected helpers also fail isolation.
private def mutations : List (String × Nat × Nat × Nat) := [
  ("branch",0xf9f,9,10),("branch",0xf42,10,13),("branch",0xf75,10,13),
  ("branch",0xf4f,7,6),("branch",0xed8,2,1),("branch",0xedb,0xd8,0xd4),
  ("bulk",0xfcb,2,1),("bulk",0xff4,2,1),("bulk",0xff0,2,1),("bulk",0x1000,3,4),
  ("bulk",0x101e,4,3),("product",0x1038,0x94,0x92),("score",0x11f7,0xe4,0xe5),
  ("score",0x11fa,0xe6,0xe4),("score",0x1211,0x44,0x43),("score",0x1215,0x4e,0x50),
  ("score",0x121f,2,1),("score",0x122b,0x92,0x93)]

private def mutate (dir : System.FilePath) (external : Bool) (bs : Bytes) (units : Units) : IO Unit := do
  for (name,i,x,y) in mutations do
    let u ← find units name
    let other := bs.set i y
    let some m := Oath.BIR.Generic.V31.decodeModule u.release.original | throw (IO.userError name)
    let some a := ABI.bind m u.target.symbol | throw (IO.userError name)
    require s!"{name} edited byte {i}" (bs[i]? == some x && x != y && (validate other).isSome &&
      (u.compare bs other a m).isNone)
    require s!"{name} regenerated sidecar {i}" (!(← recheck ⟨bs,[u]⟩ other))
    if external then validateFile (dir / s!"edit-{i}.wasm") other
  let score ← find units "score"
  let product ← find units "product"
  let swap := (((bs.set 0x1033 1).set 0x1036 0).set 0x1224 1).set 0x1229 0
  let regroup := (bs.set 0x121f 1).set 0x1229 2
  require "commute within a rounding point" (← recheck ⟨bs,[score,product]⟩ swap)
  require "regroup lanes" ((validate regroup).isSome && !(← recheck ⟨bs,[score]⟩ regroup))
  if external then
    validateFile (dir / "swapped.wasm") swap
    validateFile (dir / "regrouped.wasm") regroup

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let (bs,units) ← fixture
  let selected ← ["branch","bulk","product","score"].mapM (find units)
  require "optimized controls" (controls.all id)
  require "optimized release batch" (← recheck ⟨bs,selected⟩ bs)
  let scale ← find units "scale_probe"
  let some [(_,body)] := hints [scale.target] bs | throw (IO.userError "unrolled module")
  let ops := body.body.ops
  require "two turns and tail" ((ops.filter fun op => op matches .access 0x2a _).length == 3 &&
    (ops.filter fun op => op matches .simd 0x44 _).length == 3 &&
    ops.any (fun op => op matches .loop _) && !supported ops)
  for name in ["scale_probe","neutral"] do
    let u ← find units name
    require s!"decline {name}" (!(← recheck ⟨bs,[u]⟩ bs))
  require "decline unrolled batch" (!(← recheck ⟨bs,scale::selected⟩ bs))
  differential dir external bs units
  mutate dir external bs units
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked optimized Wasm calls, bulk memory, FP and SIMD: {cases.length} cases, {mutations.length} byte edits, 2 declines{via}"

end Checks.Wasm.Optimized
