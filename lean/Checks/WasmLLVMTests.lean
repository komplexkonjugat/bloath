import Checks.WasmLLVM
import Oath.BIR.Pin

/- Blood 0.0.28, LLVM 21. From a copy of Checks/wasm/llvm run
   blood-oath build . --release --translation --compare OUT
     --target wasm32-unknown-unknown --lto off --opt 3
   release.hex starts with the entire optimized.wasm (byte-identical to
   baseline.wasm in this build). In translation-key order each line then
   gives the symbol, *-release.bir and *-optimized.bir, with '=' denoting
   byte identity. Only wide has edits. The trap ABI below is fixed from
   the separate baseline invocation, never inferred from candidate stores.
   The four declined exports stay in the module as unselected siblings. -/
namespace Checks.Wasm.LLVM
open Oath.Wasm Oath.Wasm.LLVM
open Oath.BIR.Generic (FP)
open Oath.BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false

private def key (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def edits : List Oath.BIR.Generic.Batch.Request := [
  ⟨⟨0,0,7⟩,0,.arithmetic 7 ⟨64,false⟩ .add 5 6,some 3,[⟨351,352,.arithmetic⟩]⟩,
  ⟨⟨0,0,9⟩,0,.arithmetic 9 ⟨64,false⟩ .add 7 8,some 2,[⟨372,373,.arithmetic⟩]⟩]

private def raw (s : String) : IO Bytes := do
  return (← unhex s).data.toList.map UInt8.toNat

private def fixture : IO (Bytes × List (String × UnitSpec)) := do
  let data ← IO.FS.readFile "Checks/wasm/llvm/release.hex"
  require "LLVM scalar release capture" (Oath.BIR.Pin.hex (Oath.sha256 data.toUTF8) ==
    "e7ffea3e2a1eed3494b68611a055673f0665488b4385ea5e1a57314380f68b86")
  let first::rows := data.trimAscii.toString.splitOn "\n" | throw (IO.userError "empty release")
  let units ← rows.mapM fun row => do
    let [name,before,after] := row.splitOn " " | throw (IO.userError "release pair")
    let orig ← raw before
    let final ← if after == "=" then pure orig else raw after
    let t : Target := if name == "guarded" then
        ⟨key name,480129314,key "__blood_last_trap_ptr",1050312⟩ else {symbol := key name}
    return (name,UnitSpec.mk t ⟨orig,final,if name == "wide" then edits else []⟩)
  return (← raw first,units)

private def declines := ["neutral","add_zero","sub_zero","div_one"]

private def find (units : List (String × UnitSpec)) (name : String) : IO UnitSpec := do
  let some u := units.lookup name | throw (IO.userError name)
  return u

private def source (u : UnitSpec) (bs : Bytes) (args : List Arg) : Option (ABI × String) := do
  let m ← Oath.BIR.Generic.V31.decodeModule bs
  let a ← ABI.bind m u.target.symbol
  guard (a.entry.valid .web args)
  let go := fun mode => Arrays.drive m.image.code (m.image.code.length+1) (a.entry.start args mode)
  let (.stop s contract,_) ← go .contract | none
  let (.stop t frozen,_) ← go .frozen | none
  guard (s.id == a.id && t.id == a.id)
  match contract,frozen with
  | .returned (.word x),.returned (.word y) =>
    guard (x == y)
    return (a,toString x)
  | .denied,.trap 4 o none =>
    return (a,s!"trap 5 {o.getD 0xffffffff} {u.target.physical} 0")
  | _,_ => none

private def machine (u : UnitSpec) (s : State) : Option String := do
  match s.control with
  | .returned [v] =>
    guard (!s.store.poisoned)
    return toString v.bits
  | .trapped .unreachable =>
    guard (s.store.poisoned && (s.reuse u.target.symbol [word .i32 0]).isNone &&
      (s.store.invoke u.target.symbol [word .i32 0] true).isNone)
    let m ← s.store.memory
    let [k,o,f,r] ← m.record u.target.base | none
    guard (m.load (u.target.base+16) 4 == some 2)
    return s!"trap {k} {o} {f} {r}"
  | _ => none

private def s32 := 0x7f800123
private def s64 := 0x7ff0000000000123

private def cases : List (String × List Nat) := [
  ("fold",[]),("mask",[0xdeadbeef]),("times",[0xffffffff]),("wide",[0]),("wide",[255]),
  ("guarded",[127]),("guarded",[128]),("select_word",[0,s32,0]),("select_word",[1,0,s32]),
  ("negate",[s32]),("negate",[0x80000000]),("abs64",[s64+2^63]),("sign",[s64]),
  ("plus",[0x3f800000,0x40000000]),("plus",[s32,0]),("plus",[0x80000000,0x80000000]),
  ("neutral",[s32]),("add_zero",[s32]),("sub_zero",[s64]),("div_one",[s64])]

private def node := r#"
const [file, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
for (const input of inputs) {
  const [name, ...words] = input.split(',');
  const args = words.map(s => s.endsWith('n') ? BigInt(s.slice(0,-1)) : Number(s));
  const ex = new WebAssembly.Instance(mod).exports;
  try {
    const r = ex[name](...args);
    console.log(typeof r === 'bigint' ? BigInt.asUintN(64,r).toString() : r >>> 0);
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError && e.message === 'unreachable')) throw e;
    const view = new DataView(ex.memory.buffer), p = ex.__blood_last_trap_ptr();
    if (view.getUint32(p+16,true) !== 2) throw new Error('instance still active');
    console.log('trap ' + [0,4,8,12].map(i => view.getUint32(p+i,true)).join(' '));
  }
}
"#

private def wabt (path : System.FilePath) (bs : Bytes) : IO Unit := do
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let r ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  unless r.exitCode == 0 do throw (IO.userError s!"wasm-validate {path}: {r.stderr}")

private def differential (dir : System.FilePath) (external : Bool) (wasm : Bytes)
    (units : List (String × UnitSpec)) : IO Unit := do
  let mut inputs := #[]
  let mut answers := []
  for (name,ns) in cases do
    let u ← find units name
    let args := ns.map Arg.word
    let some (a,bir) := source u u.release.original args | throw (IO.userError s!"BIR {name}")
    let some (_,post) := source u u.release.candidate args | throw (IO.userError s!"edited BIR {name}")
    let some first := a.invoke wasm args | throw (IO.userError s!"invoke {name}")
    let some got := (run 128 first).bind (machine u) | throw (IO.userError s!"Wasm {name}")
    require s!"{name}: checked vs edited BIR" (bir == post)
    if declines.contains name then
      let f := if ns == [s32] then FP.f32 else FP.f64
      require s!"{name}: signaling input survived elision" (got == toString (ns.headD 0) &&
        bir == toString f.nan && !permits f (floatType f) f.nan (ns.headD 0)
          (fun _ => canonicalInput f (ns.headD 0)))
    else require s!"{name}: Wasm {got}, BIR {bir}" (got == bir)
    if name == "wide" then
      require "narrow argument rejected before conversion" ((a.invoke wasm [.word 256]).isNone &&
        (a.invoke wasm [.word (2^32)]).isNone && (a.invoke wasm [.view 0 []]).isNone)
    let xs := (a.inputs.zip ns).map fun (x,n) => toString n ++ if x.ty == .i64 then "n" else ""
    inputs := inputs.push (String.intercalate "," (name::xs))
    answers := (name,first,got)::answers
  if external then
    let path := dir / "release.wasm"
    wabt path wasm
    let result ← IO.Process.output {cmd := "node",args := #["-e",node,path.toString] ++ inputs}
    let lines := result.stdout.trimAscii.toString.splitOn "\n"
    require s!"V8: {result.stderr}" (result.exitCode == 0 && lines.length == cases.length)
    for ((name,first,canonical),got) in answers.reverse.zip lines do
      if name == "plus" && canonical == toString FP.f32.nan then
        let some y := got.toNat? | throw (IO.userError got)
        -- The fifth instruction is the only arithmetic operation. Replay
        -- V8's exact reply, then require a bit-exact reinterpret and return.
        let some s := drive [.usual,.usual,.usual,.usual,.payload y] first
          | throw (IO.userError s!"unpermitted V8 arithmetic result {got}")
        let u ← find units name
        require "V8 payload" (((run 8 s).bind (machine u)) == some got)
      else require s!"V8 {name}: {got}, machine {canonical}" (got == canonical)

-- In addition to the complete job, run semantic comparison directly.
-- A changed handler can fail the sibling check before the walker runs.
private def mutations : List (String × Nat × Nat × Nat) := [
  ("wide",0x1024,0x7c,0x7d),("wide",0x101a,0x82,0x83),("times",0x100e,0x74,0x76),
  ("plus",0xfe5,0x92,0x93),("select_word",0xfeb,2,1),("guarded",0xfb2,0x49,0x4b),
  ("guarded",0xfb3,0x0d,0x0c),("guarded",0xfbe,8,7),("guarded",0xf5d,5,4),
  ("guarded",0xfbc,0,1),("guarded",0xfb6,0xa2,0xa3),("guarded",0xf78,0,1),
  ("guarded",0xf81,2,1)]

private def recheck (j : Job) (bs : Bytes) : IO Bool := do
  let some h := hints j.targets bs | throw (IO.userError "regenerating LLVM sidecar")
  return j.check bs h

private def mutate (dir : System.FilePath) (external : Bool) (bs : Bytes)
    (units : List (String × UnitSpec)) : IO Unit := do
  for (name,i,x,y) in mutations do
    let u ← find units name
    let other := bs.set i y
    let some m := Oath.BIR.Generic.V31.decodeModule u.release.candidate | throw (IO.userError name)
    let some a := ABI.bind m u.target.symbol | throw (IO.userError name)
    require s!"{name} edited byte {i}" (bs[i]? == some x && x != y && (validate other).isSome &&
      (Oath.Wasm.LLVM.compare u.target other a m).isNone)
    require s!"{name} regenerated sidecar {i}" (!(← recheck ⟨bs,[u]⟩ other))
    if external then wabt (dir / s!"edit-{i}.wasm") other
  let w ← find units "wide"
  let one := {w with release := {w.release with requests := edits.take 1}}
  require "incomplete simultaneous edit" (!(← recheck ⟨bs,[one]⟩ bs))
  let other := bs.set 0xfa7 14
  require "unselected sibling byte" (bs[0xfa7]? == some 15 && (validate other).isSome &&
    (w.prove bs other).isSome && !(← recheck ⟨bs,[w]⟩ other))
  if external then wabt (dir / "sibling.wasm") other
  let g ← find units "guarded"
  let wrong := {g.target with physical := g.target.physical+1}
  let some lie := hints [wrong] bs | throw (IO.userError "sidecar")
  require "sidecar cannot choose trap identity" (!(Job.check ⟨bs,[g]⟩ bs lie) &&
    !(← recheck ⟨bs,[{g with target := wrong}]⟩ bs))

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let (bs,units) ← fixture
  let selected := units.filterMap fun (n,u) => if declines.contains n then none else some u
  let j : Job := ⟨bs,selected⟩
  require "LLVM scalar batch" (controls.all id && selected.length == 10 && (← recheck j bs))
  for name in declines do
    let u ← find units name
    require s!"{name} unrestricted elision" (!(← recheck ⟨bs,[u]⟩ bs))
  require "one refusal blocks the full batch" (!(← recheck ⟨bs,units.map Prod.snd⟩ bs))
  differential dir external bs units
  mutate dir external bs units
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked LLVM Wasm: {selected.length} exports, {edits.length} simultaneous edits, {declines.length} elisions refused, {cases.length} cases, {mutations.length+1} byte edits{via}"

end Checks.Wasm.LLVM
