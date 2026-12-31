import Checks.WasmLLVMLoops
import Oath.Wasm.LLVM.Optimized.Sound
import Checks.Arrays
import Checks.Translator
import Oath.BIR.Pin

/- Blood 0.0.28, LLVM 21. Build copies of Checks/wasm/walk and its
   separate padded package with
     blood build --emit cdylib --target wasm32-unknown-unknown
       --release --opt 3 --lto thin
   release.hex holds the stock module, the proposed module and a separate
   stock unrolled negative (pack without the early break). Each remaining
   line is a name, original release link and proposed link ('=' for equal).
   padded/release.hex has just the stock module followed by link rows.
   Capture single-export links with link_bir_named from each release library.
   The test driver proposes the four promotions below in the linked frames
   and at direct emission, including ownership on the two reads. This is
   independent of automatic proof discovery. The proposal has no authority:
   validate the exact edits and replay both binaries on the checked link.
   peek keeps the bounds handler live and stays outside the selection. -/
namespace Checks.Wasm.Loops
open Oath.Wasm Oath.Wasm.LLVM.Loops
open Oath.BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false

private def key (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def edits : String → List Oath.BIR.Generic.Batch.Request
  | "lower" => [
    ⟨⟨0,3,8⟩,0,.arithmetic 15 ⟨32,false⟩ .add 9 14,some 13,[⟨834,835,.arithmetic⟩]⟩,
    ⟨⟨0,3,12⟩,0,.load 18 0 17 ⟨32,.slice none⟩,some 25,[⟨882,883,.ownership⟩,⟨892,893,.bounds⟩]⟩,
    ⟨⟨0,6,2⟩,0,.arithmetic 23 ⟨32,false⟩ .add 22 21,some 32,[⟨1017,1018,.arithmetic⟩]⟩]
  | "scan" => [
    ⟨⟨0,8,6⟩,0,.load 18 0 17 ⟨32,.slice none⟩,some 26,[⟨847,848,.ownership⟩,⟨857,858,.bounds⟩]⟩]
  | _ => []

private def raw (s : String) : IO Bytes := do
  return (← unhex s).data.toList.map UInt8.toNat

private def capture (file pin : String) : IO (List String) := do
  let data ← IO.FS.readFile s!"Checks/wasm/walk/{file}"
  require s!"LLVM loop capture {file}" (Oath.BIR.Pin.hex (Oath.sha256 data.toUTF8) == pin)
  return data.trimAscii.toString.splitOn "\n"

-- Fix the writable interval and trap-time stack pointer independently of
-- discovery. The two padded exports both leave eight bytes below the array.
private def subjects (rows : List String) : IO (List (String × Subject)) := do
  let frame := fun (size reserve : Nat) => Area.mk (1048576-size) size (some (0,1048576-reserve))
  rows.mapM fun row => do
    let [name,before,after] := row.splitOn " " | throw (IO.userError "release pair")
    let orig ← raw before
    let final ← if after == "=" then pure orig else raw after
    let (owner,area) := match name with
      | "mark" => (389137786,frame 256 256)
      | "pack" => (887565410,frame 256 256)
      | "mark200" => (1586795291,frame 200 208)
      | "pack625000" => (2115109497,frame 625000 625008)
      | _ => (0,clean)
    let target : LLVM.Target := ⟨key name,owner,key "__blood_last_trap_ptr",1050312⟩
    return (name,Subject.mk target ⟨orig,final,edits name⟩ area)

private def get (units : List (String × Subject)) (name : String) : IO Subject := do
  let some u := units.lookup name | throw (IO.userError name)
  return u

private def replay (j : Job) (bs : Bytes) : IO Bool := do
  let some h := LLVM.hints j.targets bs | throw (IO.userError "LLVM loop sidecar")
  return j.check bs h

-- Exercise the word ABI of the optimized batch with the same five
-- scalar and owned-array loops as the dedicated loop validator.
private def cyclic (bs : Bytes) (units : List (String × Subject)) (names : List String) : IO Unit := do
  let selected ← names.mapM fun name => do
    let u ← get units name
    let r := u.area
    let policy : LLVM.Optimized.Policy :=
      {stack := ⟨r.base,r.base+r.size⟩,trapSP := r.stack.map Prod.snd,cyclic := true}
    return LLVM.Optimized.Subject.mk u.target u.release (some policy)
  let j : LLVM.Optimized.Job := ⟨bs,selected⟩
  let some h := LLVM.hints j.targets bs | throw (IO.userError "optimized loop sidecar")
  require s!"optimized loop batch {names}" (j.check bs h)

private def source (u : Subject) (bs : Bytes) (args : List Arg) : Option (Exported × String) := do
  let m ← Oath.BIR.Generic.V31.decodeModule bs
  let e ← bindExport m u.target.symbol
  guard (e.valid .web args)
  let run := fun mode => Arrays.drive m.image.code 20000 (e.start args mode)
  let (.stop s contract,_) ← run .contract | none
  let (.stop t frozen,_) ← run .frozen | none
  guard (s.id == e.id && t.id == e.id)
  match contract,frozen with
  | .returned (.word x),.returned (.word y) =>
    guard (x == y)
    return (e,toString x)
  | .denied,.trap 4 o none =>
    return (e,s!"trap 5 {o.getD 0xffffffff} {u.target.physical} 0")
  | _,_ => none

private def machine (u : Subject) (s t : State) : Option String := do
  let before ← s.store.memory
  let after ← t.store.memory
  if let some (_,sp) := u.area.stack then
    for j in [sp:u.area.base] do
      guard (before.read j == some 0xa5 && after.read j == before.read j)
  match t.control with
  | .returned [v] =>
    guard (!t.store.poisoned && t.store.globals == s.store.globals)
    for j in [u.area.base-1,1048576,u.target.base] do
      guard (before.read j == after.read j)
    return toString v.bits
  | .trapped .unreachable =>
    guard (t.store.poisoned && t.store.globals == u.area.onTrap s.store.globals &&
      (t.reuse u.target.symbol []).isNone && (t.store.invoke u.target.symbol [] true).isNone)
    let [k,o,f,r] ← after.record u.target.base | none
    guard (after.load (u.target.base+16) 4 == some 2 &&
      t.store.stores == [(u.target.base+16,2),(u.target.base+12,r),
        (u.target.base+8,f),(u.target.base+4,o)])
    return s!"trap {k} {o} {f} {r}"
  | _ => none

-- Use the module's actual initial bytes, including an unaligned slice
-- and the high-bit word in the data segment, on all three engines.
private def cases : List (String × List Arg) := [
  ("mix",[.word 0]),("mix",[.word 1]),("mix",[.word 16]),
  ("scan",[.view 0 []]),("scan",[.view 1048588 [0xfffffff4]]),
  ("scan",[.view 1048576 [0x6474733c,0x3e74722e,0,0xfffffff4,0]]),
  ("lower",[.view 0 [],.word 0]),("lower",[.view 4 [],.word 1]),
  ("lower",[.view 5 [0,0,0],.word 1]),("lower",[.view 1048584 [0,0xfffffff4],.word 1]),
  ("lower",[.view 1048584 [0,0xfffffff4],.word 0xffffffff]),
  ("mark",[.word 0,.word 7]),("mark",[.word 8,.word 4]),("mark",[.word 256,.word 255]),
  ("mark",[.word 257,.word 0]),("mark",[.word 0,.word 256]),
  ("pack",[.word 0,.word 3]),("pack",[.word 8,.word 2]),("pack",[.word 17,.word 2]),
  ("pack",[.word 2048,.word 0]),("pack",[.word 2049,.word 0]),("pack",[.word 1,.word 256])]

private def paddedCases : List (String × List Arg) := [
  ("mark200",[.word 0,.word 199]),("mark200",[.word 200,.word 199]),
  ("mark200",[.word 201,.word 0]),("mark200",[.word 1,.word 200]),
  ("pack625000",[.word 0,.word 624999]),("pack625000",[.word 17,.word 2]),
  ("pack625000",[.word 5000000,.word 0]),("pack625000",[.word 5000001,.word 0]),
  ("pack625000",[.word 0,.word 625000])]

private def node := r#"
const [file, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
for (const input of inputs) {
  const [name, sp, base, ...args] = input.split(',');
  const ex = new WebAssembly.Instance(mod).exports;
  const bytes = new Uint8Array(ex.memory.buffer), saved = bytes[1048576];
  const padding = bytes.subarray(+sp,+base);
  padding.fill(0xa5);
  try {
    const r = ex[name](...args.map(Number));
    console.log(r >>> 0);
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError && e.message === 'unreachable')) throw e;
    const view = new DataView(ex.memory.buffer), p = ex.__blood_last_trap_ptr();
    if (view.getUint32(p+16,true) !== 2) throw new Error('instance still active');
    console.log('trap ' + [0,4,8,12].map(i => view.getUint32(p+i,true)).join(' '));
  }
  if (bytes[1048576] !== saved || !padding.every(b => b === 0xa5))
    throw new Error('caller byte or alignment padding changed');
}
"#

private def validateFile (path : System.FilePath) (bs : Bytes) : IO Unit := do
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let run ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  require s!"WABT validation: {run.stderr}" (run.exitCode == 0)

private def wabt (path : System.FilePath) (name : String) (args : List Nat)
    (expected : String) (u : Subject) : IO Unit := do
  let xs := args.flatMap fun i => ["-a",s!"i32:{i}"]
  let trap := expected.startsWith "trap "
  let run ← IO.Process.output {cmd := "wasm-interp",args := #[path.toString,"-r",name] ++
    xs.toArray ++ if trap then #["--trace"] else #[]}
  let output := run.stdout.trimAscii.toString
  require s!"WABT {name}: {run.stderr}" (run.exitCode == 0)
  if trap then
    if let some (g,sp) := u.area.stack then
      let sets := (output.splitOn "\n").filterMap fun line =>
        (line.splitOn " | global.set ")[1]?
      require s!"WABT trapped stack pointer {name}: {sets}" (sets == [s!"${g}, {sp}"])
    let stores := (output.splitOn "\n").filterMap fun line =>
      (line.splitOn " | i32.store ")[1]?
    let want := ((expected.splitOn " ").drop 1 ++ ["2"]).zipIdx.map fun (v,i) =>
      s!"$0:0+${u.target.base+4*i}, {v}"
    require s!"WABT trap {name}: {stores}" (output.endsWith "=> error: unreachable executed" && stores == want)
  else require s!"WABT {name}: {output}" (output.endsWith ("=> i32:" ++ expected))

private def differential (path : System.FilePath) (external : Bool) (bs : Bytes)
    (units : List (String × Subject)) (inputsToCheck : List (String × List Arg)) : IO Unit := do
  if external then validateFile path bs
  let some memory := (load bs).bind Instance.memory | throw (IO.userError "initial memory")
  let mut inputs := #[]
  let mut expected := #[]
  for (name,args) in inputsToCheck do
    let u ← get units name
    let sp := (u.area.stack.map Prod.snd).getD u.area.base
    let some memory := memory.fill sp 0xa5 (u.area.base-sp) | throw (IO.userError "padding")
    for arg in args do
      if let .view b xs := arg then
        require s!"{name} memory mapping" (xs.zipIdx.all fun (x,i) => memory.load (b+4*i) 4 == some x)
    let some (e,a) := source u u.release.original args | throw (IO.userError s!"BIR {name}")
    let some (_,b) := source u u.release.candidate args | throw (IO.userError s!"edited BIR {name}")
    let some s := invoke bs e args memory | throw (IO.userError s!"invoke {name}")
    let some c := (run 12000 s).bind (machine u s) | throw (IO.userError s!"Wasm {name}")
    require s!"{name}: checked {a}, edited {b}, Wasm {c}" (a == b && b == c)
    if external then wabt path name (words args) a u
    inputs := inputs.push (String.intercalate "," (name::(sp::u.area.base::words args).map toString))
    expected := expected.push a
  if external then
    let result ← IO.Process.output {cmd := "node",args := #["-e",node,path.toString] ++ inputs}
    require s!"V8 loop results: {result.stderr} {result.stdout}" (result.exitCode == 0 &&
      result.stdout.trimAscii.toString.splitOn "\n" == expected.toList)

-- Single-byte, type-correct edits in the optimized module. Include a
-- changed handler as well as shifts, both bounds, both select arms,
-- a one-byte caller overwrite, cleanup, the peeled IV and the stride.
private def editsWasm : List (String × Nat × Nat × Nat) := [
  ("lower",0xf73,0x71,0x72),("lower",0xf7a,1,2),("lower",0xf83,3,1),("lower",0xf9a,4,3),
  ("lower",0xf89,2,3),("lower",0xfa0,0x49,0x4b),
  ("mark",0xfc9,0x80,0x81),("mark",0xfef,0x80,0x81),("mark",0x1017,0x3a,0x36),
  ("mark",0x1019,0,1),("mark",0x101f,1,2),("mark",0x1032,0x80,0x81),("mark",0xeee,0,1),
  ("mark",0xef7,2,1),("mix",0x105a,1,2),("mix",0x1069,0x7f,0x7e),("mix",0x1072,0x4f,0x49),
  ("pack",0x10dd,3,2),("pack",0x10ec,7,6),("pack",0x10ee,0x74,0x76),("pack",0x10f8,1,2),
  ("scan",0x11e3,4,8)]

-- Shift the store's i32.const 8 to 9, so the final byte lands at top.
private def paddedEdits : List (String × Nat × Nat × Nat) := [("mark200",0xf01,8,9)]

private def mutate (dir : System.FilePath) (external : Bool) (bs : Bytes)
    (units : List (String × Subject)) (changes : List (String × Nat × Nat × Nat)) : IO Unit := do
  for (name,i,x,y) in changes do
    let u ← get units name
    let other := bs.set i y
    let some m := Oath.BIR.Generic.V31.decodeModule u.release.original | throw (IO.userError name)
    let some e := bindExport m u.target.symbol | throw (IO.userError name)
    require s!"{name} byte {i}" (bs[i]? == some x && x != y && (validate other).isSome &&
      (Oath.Wasm.LLVM.Loops.compare other u.target e (u.spec m) u.area).isNone)
    require s!"{name} regenerated sidecar {i}" (!(← replay ⟨bs,[u]⟩ other))
    if external then validateFile (dir / s!"edit-{i}.wasm") other
    if i == 0x1019 || i == 0xf01 then
      let some mem := (load other).bind Instance.memory | throw (IO.userError name)
      let some s := invoke other e [.word u.area.size,.word 0] mem | throw (IO.userError name)
      let some after := (run 12000 s).bind (·.store.memory) | throw (IO.userError name)
      require "offset edit clobbers the first caller byte"
        (mem.load 1048576 1 == some 0x3c && after.load 1048576 1 == some (u.area.size-1))

private def reject (dir : System.FilePath) (external : Bool) (bs unrolled : Bytes)
    (units : List (String × Subject)) : IO Unit := do
  let pack ← get units "pack"
  let some w := validate unrolled | throw (IO.userError "unrolled module")
  let some f := (w.exported pack.target.symbol).bind w.definition | throw (IO.userError "unrolled pack")
  let localCount := f.sig.params.length + (f.body.locals.map Prod.fst).sum
  require "stock unrolled equality recurrence" ((List.range localCount).any
    (fun i => Oath.Wasm.LLVM.Loops.Plan.latch i f.body.ops == some 2) &&
    !(← replay ⟨unrolled,[pack]⟩ unrolled))
  if external then validateFile (dir / "unrolled.wasm") unrolled
  let lower ← get units "lower"
  let partialEdit := {lower with release := {lower.release with requests := (edits "lower").take 2}}
  require "incomplete edit set" (!(← replay ⟨bs,[partialEdit]⟩ bs))
  let sibling := bs.set 0x115d 3
  require "unselected peek changed" (bs[0x115d]? == some 2 && (validate sibling).isSome &&
    (lower.prove bs sibling).isSome && !(← replay ⟨bs,[lower]⟩ sibling))
  if external then validateFile (dir / "sibling.wasm") sibling

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let before::after::unroll::rows ← capture "release.hex"
    "ce942ee7c5dcd8d094eca87f50fc68a3725effca6c065a6373491d090e49413e" | throw (IO.userError "release")
  let old ← raw before
  let new ← raw after
  let units ← subjects rows
  let j : Job := ⟨old,units.map Prod.snd⟩
  require "LLVM loop release links" (controls.all id && units.length == 5 && (← replay j new))
  cyclic old units ["mix","mark","pack"]
  differential (dir / "stock.wasm") external old units cases
  differential (dir / "proposed.wasm") external new units cases
  mutate dir external new units editsWasm
  reject dir external new (← raw unroll) units
  let stock::links ← capture "padded/release.hex"
    "b2b98cf35cc32df6db57ac08aaff0b777fcb94cd914faa367482407936e37bd2" | throw (IO.userError "padded")
  let padded ← raw stock
  let extra ← subjects links
  require "LLVM padded array links" (extra.length == 2 && (← replay ⟨padded,extra.map Prod.snd⟩ padded))
  cyclic padded extra ["mark200","pack625000"]
  differential (dir / "padded.wasm") external padded extra paddedCases
  mutate dir external padded extra paddedEdits
  let via := if external then " with WABT and V8" else ""
  let calls := 2*cases.length+paddedCases.length
  let changes := editsWasm.length+1+paddedEdits.length
  IO.println s!"Checked LLVM Wasm loops: {units.length+extra.length} exports, 4 promotions, {calls} calls, {changes} byte edits{via}"

end Checks.Wasm.Loops
