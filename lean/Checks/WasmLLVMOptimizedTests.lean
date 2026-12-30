import Checks.WasmLLVMOptimized
import Checks.Arrays
import Checks.Translator
import Oath.BIR.Pin

/- Blood 0.0.27, LLVM 21. In a copy of Checks/wasm/optimized run
     blood build . --emit cdylib --target wasm32-unknown-unknown
       --release --opt 3 --lto thin
   release.hex starts with the entire stock module. The other lines are
   export name and v33 single-export release link (safety_link on the
   release target program). The probes package uses the same format.
   The capture builds produced the same Wasm as the stock compiler.
   In the separate wide package the second line is the proposed module.
   Each export has a checked link and a proposed link ('=' for equal).
   Promote the addition in promoted at direct emission and in the linked
   BIR. The full-width checked export keeps the handler live. The consumer
   fixes the request, physical ID and stack window for both modules. -/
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

private def fixture (dir hash : String) : IO (Bytes × Units) := do
  let data ← IO.FS.readFile s!"Checks/wasm/optimized/{dir}release.hex"
  require "LLVM call and SIMD capture" (Oath.BIR.Pin.hex (Oath.sha256 data.toUTF8) == hash)
  let first::rows := data.trimAscii.toString.splitOn "\n" | throw (IO.userError "empty release")
  let units ← rows.mapM fun row => do
    let [name,bytes] := row.splitOn " " | throw (IO.userError "release link")
    let b ← raw bytes
    let t : Target := match name with
      | "branch" => ⟨key name,806706101,key "__blood_last_trap_ptr",1050312⟩
      | "bounded" => ⟨key name,1905719040,key "__blood_last_trap_ptr",1050312⟩
      | _ => {symbol := key name}
    let policy : Option Policy := match name with
      | "branch" => some {owner := 1}
      | "bulk" => some {stack := ⟨1048064,1048576⟩}
      | "leaf64" => some {stack := ⟨1048512,1048576⟩}
      | "bounded" | "unseen_i64_call" | "unseen_rec_i64" => some {}
      | _ => none
    return (name,Subject.mk t ⟨b,b,[]⟩ policy)
  return (← raw first,units)

private def promotion : Oath.BIR.Generic.Batch.Request :=
  ⟨⟨0,0,4⟩,0,.arithmetic 4 ⟨32,false⟩ .add 2 3,some 0,[⟨307,308,.arithmetic⟩]⟩

private def wide : IO (Bytes × Bytes × Units) := do
  let data ← IO.FS.readFile "Checks/wasm/optimized/wide/release.hex"
  require "LLVM wide release links" (Oath.BIR.Pin.hex (Oath.sha256 data.toUTF8) ==
    "1307f3fd154e6b4cf945722445606773d6e9188c21d2c2d2ec17c058b6762647")
  let first::second::rows := data.trimAscii.toString.splitOn "\n" | throw (IO.userError "wide release")
  let units ← rows.mapM fun row => do
    let [name,before,after] := row.splitOn " " | throw (IO.userError "wide link")
    let orig ← raw before
    let prop ← if after == "=" then pure orig else raw after
    let edits := if name == "promoted" then [promotion] else []
    let physical := match name with
      | "bulk_u32" => 963919178
      | "bulk_u32_100" => 215422994
      | _ => 0
    let t : Target := ⟨key name,physical,key "__blood_last_trap_ptr",1050312⟩
    let w : Option Policy := match name with
      | "bulk_u32" => some {stack := ⟨1048064,1048576⟩,trapSP := some 1048064}
      | "bulk_u32_100" => some {stack := ⟨1048368,1048576⟩,trapSP := some 1048368}
      | "call_mem" => some {stack := ⟨1048064,1048576⟩}
      | "call_mem_u8" => some {stack := ⟨1048512,1048576⟩}
      | "quotient" | "doublet" | "absolute" | "negative" | "sign" => none
      | _ => some {}
    return (name,Subject.mk t ⟨orig,prop,edits⟩ w)
  return (← raw first,← raw second,units)

private def find (units : Units) (name : String) : IO Subject := do
  let some u := units.lookup name | throw (IO.userError name)
  return u

private def recheck (j : Job) (bs : Bytes) : IO Bool := do
  let some h := hints j.targets bs | throw (IO.userError "regenerating optimized sidecar")
  return j.check bs h

private def outside (u : Subject) :=
  let w := (u.policy.getD {}).stack
  if w.low < w.top then w.low-1 else 1048575

private def machine (u : Subject) (s t : State) : Option String := do
  let mem ← t.store.memory
  let before ← s.store.memory
  guard (before.read (outside u) == mem.read (outside u) &&
    before.read 1048576 == mem.read 1048576)
  match t.control with
  | .returned [v] =>
    guard (!t.store.poisoned && t.store.globals == s.store.globals && t.store.stores.isEmpty)
    return toString v.bits
  | .trapped .unreachable =>
    guard (t.store.poisoned && t.store.globals == (u.policy.getD {}).onTrap s.store.globals &&
      (t.reuse u.target.symbol []).isNone &&
      (t.store.invoke u.target.symbol [] true).isNone)
    let [k,o,f,r] ← mem.record u.target.base | none
    guard (mem.load (u.target.base+16) 4 == some 2 && t.store.stores ==
      [(u.target.base+16,2),(u.target.base+12,r),(u.target.base+8,f),(u.target.base+4,o)])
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
    let owner := (u.policy.getD {}).owner
    guard (k == l && o == r && i.getD a.id == owner && j.getD b.id == owner)
    return (s,s!"trap {k+1} {o.getD 0xffffffff} {u.target.physical} 0")
  | .denied,.trap 4 o none =>
    guard (a.id == e.id && b.id == e.id && a.saved.isEmpty && b.saved.isEmpty)
    return (s,s!"trap 5 {o.getD 0xffffffff} {u.target.physical} 0")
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

private def one64 := 0x3ff0000000000000
private def signaling64 := 0x7ff0000000000123

private def wideCases : List (String × List Nat) := [
  ("call_u32",[0x80000000]),("call_u32",[0xffffffff]),
  ("call_i64",[0xffffffffffffffff,1]),("call_i64",[0x8000000000000000,0x76543210]),
  ("call_two_u8",[0,255]),("call_two_u8",[255,7]),
  ("rec_u32",[0]),("rec_u32",[2]),("rec_u32",[0xffffffff]),
  ("call_mem",[5]),("call_mem",[255]),("call_mem_u8",[68]),("call_mem_u8",[255]),
  ("bulk_u32",[3]),("bulk_u32",[7]),("bulk_u32",[255]),("bulk_u32",[256]),
  ("bulk_u32_100",[99]),("bulk_u32_100",[100]),("bulk_u32_100",[0xffffffff]),
  ("promoted",[0]),("promoted",[65535]),
  ("negative",[0]),("negative",[signaling]),("absolute",[0xfff0000000000123]),
  ("absolute",[0x8000000000000000]),("sign",[0]),("sign",[signaling64]),
  ("quotient",[one,one]),("quotient",[signaling,one]),("quotient",[0x40000000,0]),
  ("doublet",[one64,one64]),("doublet",[signaling64,one64]),("doublet",[0,0x8000000000000000])]

private def probeCases : List (String × List Nat) := [
  ("leaf64",[68]),("leaf64",[255]),
  ("bounded",[0]),("bounded",[2]),("bounded",[7]),("bounded",[8]),
  ("unseen_i64_call",[0x8000000000000000,0x76543210]),("unseen_i64_call",[0xffffffffffffffff,1]),
  ("unseen_rec_i64",[0,0x8000000000000000]),("unseen_rec_i64",[2,3]),
  ("unseen_rec_i64",[0xffffffff,0xffffffffffffffff]),
  ("doublet_zero",[one64,one64]),("doublet_zero",[one64,0xbff0000000000000]),
  ("doublet_zero",[signaling64,one64])]

private def node := r#"
const [file, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
for (const input of inputs) {
  const [name, width, outside, ...words] = input.split(',');
  const ex = new WebAssembly.Instance(mod).exports;
  const view = new DataView(ex.memory.buffer);
  const boundary = view.getUint8(1048576);
  try {
    const r = ex[name](...words.map(arg => {
      const [type, bits] = arg.split(':');
      return type === 'i64' ? BigInt(bits) : Number(bits);
    }));
    if (name === 'scale_probe' && !Object.is(r,0)) throw new Error('tail');
    console.log(width === '64' ? BigInt.asUintN(64,r).toString() : r >>> 0);
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError && e.message === 'unreachable')) throw e;
    const p = ex.__blood_last_trap_ptr();
    if (p !== 1050312 || view.getUint32(p+16,true) !== 2) throw new Error('retirement');
    console.log('trap ' + [0,4,8,12].map(i => view.getUint32(p+i,true)).join(' '));
  }
  if (view.getUint8(+outside) || view.getUint8(1048576) !== boundary) throw new Error('stack');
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

private def wabt (path : System.FilePath) (name : String) (words : List String) (s : State)
    (expected : String) (u : Subject) : IO Unit := do
  let ty := if s.out == [.i64] then "i64" else "i32"
  let args := words.flatMap fun arg => ["-a",arg]
  let trap := expected.startsWith "trap "
  let r ← IO.Process.output {cmd := "wasm-interp",args := #[path.toString,"-r",name] ++ args.toArray ++
    if trap then #["--trace"] else #[]}
  let out := r.stdout.trimAscii.toString
  require s!"WABT {name}: {r.stderr}" (r.exitCode == 0)
  if trap then
    let sets := (out.splitOn "\n").filterMap fun line => (line.splitOn " | global.set ")[1]?
    let stack := (u.policy.getD {}).trapSP.toList.map fun sp => s!"$0, {sp}"
    require s!"WABT trap stack {name}: {sets}" (sets == stack)
    let stores := (out.splitOn "\n").filterMap fun line => (line.splitOn " | i32.store ")[1]?
    let want := ((expected.splitOn " ").drop 1 ++ ["2"]).zipIdx.map fun (v,i) =>
      s!"$0:0+${1050312+4*i}, {v}"
    require "WABT nested trap and retirement" (stores == want && out.endsWith "=> error: unreachable executed")
  else if name == "scale_probe" then
    require "WABT tail" (expected == "0" && out.endsWith "=> f32:0.000000")
  else
    let [_,v] := out.splitOn s!"=> {ty}:" | throw (IO.userError out)
    compareEngine "WABT" name s expected v

private def differential (path : System.FilePath) (external : Bool) (bs : Bytes) (units : Units)
    (inputsToCheck : List (String × List Nat)) : IO Unit := do
  if external then validateFile path bs
  let mut inputs := #[]
  let mut answers := []
  for (name,ns) in inputsToCheck do
    let u ← find units name
    let some (s,bir) := source u bs ns | throw (IO.userError s!"BIR {name} {ns}")
    if !u.release.requests.isEmpty then
      let edited := {u with release := {u.release with original := u.release.candidate}}
      let some (_,post) := source edited bs ns | throw (IO.userError s!"edited BIR {name} {ns}")
      require "checked and promoted BIR" (post == bir)
    let some got := (run bs.length s).bind (machine u s) | throw (IO.userError s!"Wasm {name}")
    if name == "neutral" then
      require "neutral retains signaling NaN" (got == toString signaling && bir == toString FP.f32.nan &&
        !permits .f32 .f32 FP.f32.nan signaling (fun _ => canonicalInput .f32 signaling))
    else require s!"{name} {ns}: BIR {bir}, Wasm {got}" (bir == got)
    if name == "score" && ns == [signaling,one] then
      let a := Oath.Wasm.pack 32 [0x7fc00001,0xffc00002,0x7fc00003,0xffc00004]
      let b := Oath.Wasm.pack 32 [0xffc00005,0x7fc00006,0xffc00007,0x7fc00008]
      let bad := Oath.Wasm.pack 32 [0xffc00005,0x7fc00006,signaling,0x7fc00008]
      let some t := drive (List.replicate 5 .usual ++ [.payload a]) s | throw (IO.userError "vector add")
      require "independent lane choices and exact mask" ((drive [.payload bad] t).isNone &&
        ((drive [.payload b] t).bind (run 32) |>.bind (machine u s)) == some "0")
    if name == "doublet" && ns == [signaling64,one64] then
      let a := Oath.Wasm.pack 64 [0x7ff8000000000001,0xfff8000000000002]
      let b := Oath.Wasm.pack 64 [0xfff8000000000003,0x7ff8000000000004]
      let bad := Oath.Wasm.pack 64 [0xfff8000000000003,signaling64]
      let some t := drive [.usual,.usual,.usual,.payload a,.usual,.usual,.usual] s
        | throw (IO.userError "f64x2 add")
      require "independent f64x2 choices before bitselect" ((drive [.payload bad] t).isNone &&
        ((drive [.payload b] t).bind (run 32) |>.bind (machine u s)) == some (toString 0x4000000000000000))
    let .run frame [] := s.control | throw (IO.userError s!"entry {name}")
    let sig := frame.fn.sig
    require s!"argument count {name}" (sig.params.length == ns.length)
    let words ← (sig.params.zip ns).mapM fun (ty,n) => match ty with
      | .i32 => pure s!"i32:{n}"
      | .i64 => pure s!"i64:{n}"
      | .f32 => pure s!"f32:{n}"
      | _ => throw (IO.userError s!"unexpected parameter of {name}")
    if external then wabt path name words s got u
    let width := if s.out == [.i64] then "64" else "32"
    inputs := inputs.push (String.intercalate "," (name::width::toString (outside u)::words))
    answers := (name,s,got)::answers
  if external then
    let r ← IO.Process.output {cmd := "node",args := #["-e",node,path.toString] ++ inputs}
    let lines := r.stdout.trimAscii.toString.splitOn "\n"
    require s!"V8: {r.stderr}" (r.exitCode == 0 && lines.length == inputsToCheck.length)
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

private def wideEdits : List (String × Nat × Nat × Nat) := [
  ("call_u32",0x1252,17,12),("call_i64",0x121e,1,0),("call_two_u8",0x1246,1,0),
  ("rec_u32",0xfb4,10,12),("rec_u32",0xfb1,1,2),("rec_u32",0x1328,10,17),
  ("call_mem",0x10d7,4,3),("call_mem",0x10b4,2,1),("call_mem_u8",0x1021,0,1),
  ("bulk_u32",0x1101,2,1),("bulk_u32",0x1119,2,1),("bulk_u32",0x113c,2,1),
  ("bulk_u32",0x112b,0,1),("bulk_u32",0x1175,0xca,0xcb),("bulk_u32",0xf8a,2,1),
  ("bulk_u32_100",0x11c9,8,9),("bulk_u32_100",0xf8d,0xd8,0xd4),
  ("promoted",0x12c5,15,14),("negative",0x12b7,0x73,0x72),
  ("absolute",0xfa1,0x83,0x84),("sign",0x133c,0x84,0x85),
  ("quotient",0x12ec,0xe7,0xe6),("quotient",0x1307,0x43,0x44),("quotient",0x12f1,2,3),
  ("doublet",0x1282,0xf2,0xf3),("doublet",0x129d,0x49,0x4a),("doublet",0x12a4,0,1)]

private def mutate (dir : System.FilePath) (external : Bool) (bs : Bytes) (units : Units)
    (changes : List (String × Nat × Nat × Nat)) : IO Unit := do
  for (name,i,x,y) in changes do
    let u ← find units name
    let other := bs.set i y
    let some m := Oath.BIR.Generic.V31.decodeModule u.release.original | throw (IO.userError name)
    let some a := ABI.bind m u.target.symbol | throw (IO.userError name)
    require s!"{name} edited byte {i}" (bs[i]? == some x && x != y && (validate other).isSome &&
      (u.compare bs other a m).isNone)
    require s!"{name} regenerated sidecar {i}" (!(← recheck ⟨bs,[u]⟩ other))
    if external then validateFile (dir / s!"{name}-{i}.wasm") other

private def equivalent (dir : System.FilePath) (external : Bool) (bs : Bytes) (units : Units) : IO Unit := do
  let score ← find units "score"
  let product ← find units "product"
  let swap := (((bs.set 0x1033 1).set 0x1036 0).set 0x1224 1).set 0x1229 0
  let regroup := (bs.set 0x121f 1).set 0x1229 2
  require "commute within a rounding point" (← recheck ⟨bs,[score,product]⟩ swap)
  require "regroup lanes" ((validate regroup).isSome && !(← recheck ⟨bs,[score]⟩ regroup))
  let bulk ← find units "bulk"
  let shifted := (bs.set 0xfb0 0x90).set 0x101d 0x90
  let room := {bulk with policy := some {stack := ⟨1048048,1048576⟩}}
  require "relocated private frame" (bs[0xfb0]? == some 0x80 && bs[0x101d]? == some 0x80 &&
    (← recheck ⟨bs,[room]⟩ shifted) && !(← recheck ⟨bs,[bulk]⟩ shifted))
  differential (dir / "shifted.wasm") external shifted [("bulk",room)] (cases.filter (·.1 == "bulk"))
  if external then
    validateFile (dir / "swapped.wasm") swap
    validateFile (dir / "regrouped.wasm") regroup

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let (bs,units) ← fixture "" "c35fe90af779650d92027861005267ac94ed34a8dc25191ce854377fc64cfc5d"
  let selected ← ["branch","bulk","product","score"].mapM (find units)
  require "optimized controls" (controls.all id)
  let q := Q.answers 0
  let mask := 2^32-1
  let some ⟨.exact ⟨.v128,blend⟩,_⟩ := calculate 0x52 .plain
    [⟨.v128,.num mask⟩,⟨.v128,.num 0⟩,⟨.v128,q.raw⟩]
    | throw (IO.userError "constant mask with f32x4 operands")
  require "constant mask preserves f32x4 lanes" (decide (blend = (Q.mix (constant mask) q (constant 0)).raw))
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
  differential (dir / "release.wasm") external bs units cases
  mutate dir external bs units mutations
  equivalent dir external bs units
  let (old,new,links) ← wide
  let promoted ← find links "promoted"
  let missing := {promoted with release := {promoted.release with requests := []}}
  require "release check elimination" (old != new && promoted.release.original != promoted.release.candidate &&
    (← recheck ⟨old,[promoted]⟩ new) && !(← recheck ⟨old,[missing]⟩ new))
  require "wide optimized release batch" (links.length == 14 && (← recheck ⟨old,links.map Prod.snd⟩ new))
  differential (dir / "wide.wasm") external old links wideCases
  differential (dir / "proposed.wasm") external new links wideCases
  mutate dir external new links wideEdits
  let (code,probes) ← fixture "probes/" "3fdd71f6141cdae185f29a3e90218b045bc33ef6778e0b1f32e96a102b947967"
  let leaf ← find probes "leaf64"
  let some [(_,body)] := hints [leaf.target] code | throw (IO.userError "direct leaf")
  require "direct private leaf stores" (!supported body.body.ops &&
    (body.body.ops.filter fun op => op matches .simd 11 (.memory _)).length == 4 &&
    (← recheck ⟨code,[leaf]⟩ code) && !(← recheck ⟨code,[{leaf with policy := some {}}]⟩ code))
  require "mixed word and SIMD exports" (probes.length == 5 && (← recheck ⟨code,probes.map Prod.snd⟩ code))
  differential (dir / "probes.wasm") external code probes probeCases
  let via := if external then " with WABT and V8" else ""
  let count := cases.length + (cases.filter (·.1 == "bulk")).length + 2*wideCases.length + probeCases.length
  let changes := mutations.length+wideEdits.length
  IO.println s!"Checked optimized Wasm calls, bulk memory, FP and SIMD: {count} cases, {changes} byte edits, 2 declines{via}"

end Checks.Wasm.Optimized
