import Checks.WasmExecution
import Checks.WasmFloat

/- Complete modules with integer observations. Reinterpret the result
   before crossing the JavaScript boundary, including the NaN cases. -/
namespace Checks.Wasm.Instructions
open Oath.Wasm
open Oath.Wasm.Structural (lengthen sectionBytes valByte)

private def program (ops : Bytes) (t : Val := .i32) : Bytes :=
  [0,97,115,109,1,0,0,0,1,5,1,96,0,1,valByte t,3,2,1,0,5,3,1,0,1,7,5,1,1,102,0,0] ++
  sectionBytes 10 (1 :: lengthen (0 :: ops ++ [11]))

-- A funcref table of size 3, initially [f,null,null]. Write [null,f,null]
-- and return is_null(0) - is_null(1) + table.size.
private def table : Bytes :=
  [0,97,115,109,1,0,0,0,1,5,1,96,0,1,127,3,2,1,0,4,4,1,112,0,3,7,5,1,1,102,0,0,
   9,7,1,0,65,0,11,1,0,10,31,1,29,0,65,1,210,0,38,0,65,0,208,112,38,0,65,0,37,0,209,65,
   1,37,0,209,107,252,16,0,106,11]

private def f32 (x : Nat) : Bytes := 0x43 :: (List.range 4).map (fun i => x / 256^i % 256)
private def f64 (x : Nat) : Bytes := 0x44 :: (List.range 8).map (fun i => x / 256^i % 256)
private def divideZero := program (f32 0 ++ f32 0 ++ [0x95,0xbc])

private def cases : List (String × Bytes × Val × Nat) :=
  let a := f32 0x40f00000 -- 7.5
  let b := f32 0x40200000 -- 2.5
  let neg := f32 0xc0300000 -- -2.75
  let pair := a ++ [0xfd,0x13] ++ b ++ [0xfd,0x13]
  let wide := f64 0x401e000000000000 ++ f64 0x4004000000000000
  let select := fun cond => program [0x41,13,0x41,26,0x41,cond,0x1c,1,0x7f]
  [("store8",program [0x41,9,0x41,0xab,2,0x3a,0,3,0x41,11,0x28,0,0],.i32,0x2b00),
   ("typed select 0",select 0,.i32,26),("typed select 3",select 3,.i32,13),
   ("table and references",table,.i32,4),
   ("f32.div",program (a ++ b ++ [0x95,0xbc]),.i32,0x40400000),
   ("f32.sub",program (a ++ b ++ [0x93,0xbc]),.i32,0x40a00000),
   ("f64.div",program (wide ++ [0xa3,0xbd]) .i64,.i64,0x4008000000000000),
   ("f32.abs",program (neg ++ [0x8b,0xbc]),.i32,0x40300000),
   ("f32.neg",program (a ++ [0x8c,0xbc]),.i32,0xc0f00000),
   ("f32.ceil",program (b ++ [0x8d,0xbc]),.i32,0x40400000),
   ("f32.trunc",program (neg ++ [0x8f,0xbc]),.i32,0xc0000000),
   ("f32x4.splat/div",program (pair ++ [0xfd,0xe7,1,0xfd,31,3,0xbc]),.i32,0x40400000),
   ("f32x4.splat/add",program (pair ++ [0xfd,0xe4,1,0xfd,31,2,0xbc]),.i32,0x41200000),
   ("i32.trunc_sat_f32_s",program (neg ++ [0xfc,0]),.i32,0xfffffffe),
   ("i32.trunc_sat_f32_u",program (f32 0x7f800000 ++ [0xfc,1]),.i32,2^32-1),
   ("i32.trunc_sat_f64_s",program (f64 0xfff0000000000000 ++ [0xfc,2]),.i32,2^31),
   ("i32.trunc_sat_f64_u",program (f64 0xc004000000000000 ++ [0xfc,3]),.i32,0),
   ("i64.trunc_sat_f32_s",program (neg ++ [0xfc,4]) .i64,.i64,2^64-2),
   ("i64.trunc_sat_f32_u",program (a ++ [0xfc,5]) .i64,.i64,7),
   ("i64.trunc_sat_f64_s",program (f64 0x7ff0000000000000 ++ [0xfc,6]) .i64,.i64,2^63-1),
   ("i64.trunc_sat_f64_u",program (f64 0x43f0000000000000 ++ [0xfc,7]) .i64,.i64,2^64-1)]

private def engine := r#"
for (const path of process.argv.slice(1)) {
  const mod = new WebAssembly.Module(require('node:fs').readFileSync(path));
  const x = new WebAssembly.Instance(mod).exports.f();
  console.log(typeof x === 'bigint' ? BigInt.asUintN(64, x).toString() : x >>> 0);
}
"#

private def compare : IO Unit := IO.FS.withTempDir fun dir => do
  let mut files := #[]
  for ((_,bs,_,_),i) in (cases ++ [("0/0",divideZero,Val.i32,0)]).zipIdx do
    let path := dir / s!"case-{i}.wasm"
    IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
    discard <| IO.Process.run {cmd := "wasm-validate",args := #[path.toString]}
    files := files.push path.toString
  let out ← IO.Process.run {cmd := "node",args := #["-e",engine] ++ files}
  let words := out.trimAscii.toString.splitOn "\n"
  require "V8 result count" (words.length == cases.length + 1)
  for ((name,_,_,expected),got) in cases.zip words do
    require s!"V8 {name}: {got}" (got.toNat? == some expected)
  require "V8 canonical 0/0" (words.getLast?.any fun s =>
    s.toNat? == some 0x7fc00000 || s.toNat? == some 0xffc00000)

-- The structural translation must still realize every BIR quiet reply.
-- Take the canonical result at the division, then choose the payload at
-- the arithmetic operation on the noncanonical constant.
private def emitted : Bool :=
  (Float.bytes (Float.neutral .f32 19 0)).any fun bs =>
    (start bs Oath.Wasm.Structural.runName [Oath.Wasm.Structural.raw 0]).any fun s =>
      let trace := List.replicate 6 Answer.usual
      (drive (trace ++ [.payload 0xffc00001]) s).isNone &&
      ((drive (trace ++ [.payload 0x7fc00000] ++ List.replicate 6 .usual ++ [.payload 0xffc00001]) s
        >>= run 32).any fun t => t.control matches .returned [⟨.i64,0xffc00001,_⟩])

def tests : IO Unit := do
  for (name,bs,ty,z) in cases do
    let some s := Execution.execute bs [102] [] | throw (IO.userError name)
    let .returned [v] := s.control | throw (IO.userError name)
    require name (v == word ty z && !s.store.poisoned)
  for z in [0x7fc00000,0xffc00000] do
    require "canonical sign" ((Execution.execute divideZero [102] []
      [.usual,.usual,.payload z]).any (Execution.returned z))
  require "canonical division" (Execution.execute divideZero [102] []
    [.usual,.usual,.payload 0xffc00001]).isNone
  require "structural BIR payload after canonical division" emitted
  let live := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  if live then compare
  let via := if live then " with WABT and V8" else ""
  IO.println s!"Checked {cases.length} Wasm numeric, memory and reference cases and 0/0{via}"

end Checks.Wasm.Instructions
