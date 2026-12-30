import Checks.WasmFloat

/- Complete Blood 0.0.28 Library links, BIR v33. Each float-*-bir.hex
   is the hex of original.bir from `goals wasm/floats.blood floats.NAME
   --safety --plan-out DIR`. Also run the existing linked f32x8 example.
   BigInt keeps signaling NaNs out of JavaScript Number conversions. -/
namespace Checks.Wasm.Float
open Oath.Wasm Oath.Wasm.Structural.Float
open Oath.BIR.Generic (FP)

private def node := r#"
const [file, ...inputs] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('node:fs').readFileSync(file));
const {run} = new WebAssembly.Instance(mod).exports;
for (const input of inputs)
  console.log(BigInt.asUintN(64, run(...input.split(',').map(BigInt))).toString());
"#

abbrev Cases := List (List Nat × Nat)

private def sourceResult (g : Image) (ns : List Nat) : Option Nat := do
  let entry := Oath.Wasm.Structural.initial g.p ns
  let (.stop _ (.returned (.word a)),_) ← Arrays.drive g.p.code g.p.code.length entry | none
  return a

private def tools (label : String) (bs : Bytes) (cases : Cases) (arithmetic : Option FP) : IO Unit :=
    IO.FS.withTempDir fun dir => do
  let path := dir / "float.wasm"
  IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
  let wabt ← IO.Process.output {cmd := "wasm-validate",args := #[path.toString]}
  unless wabt.exitCode == 0 do throw (IO.userError s!"wasm-validate {label}: {wabt.stderr}")
  let params := cases.map fun (ns,_) => String.intercalate "," (ns.map toString)
  let v8 ← IO.Process.output {cmd := "node",args := #["-e",node,path.toString] ++ params.toArray}
  let words := v8.stdout.trimAscii.toString.splitOn "\n"
  unless v8.exitCode == 0 && words.length == cases.length do
    throw (IO.userError s!"V8 {label}: {v8.stderr} got {v8.stdout}")
  for ((ns,expected),str) in cases.zip words do
    let some got := str.toNat? | throw (IO.userError s!"V8 {label}: malformed result {str}")
    let ok := match arithmetic with
      | none => got == expected
      | some f => permits f (floatType f) expected got (fun _ => false)
    require s!"V8 {label} {ns}: got {got}, canonical {expected}" ok

private def compareRuns (external : Bool) (label : String) (cases : Cases)
    (arithmetic : Option FP := none) : IO Unit := do
  let source ← faultBytes (if label == "simd" then label else "wasm/float-" ++ label)
  let some g := readProgram source | throw (IO.userError s!"reading {label}")
  let some bs := Oath.Wasm.Structural.Float.compile source | throw (IO.userError s!"emitting {label}")
  require s!"{label}: v33 byte binding" (source[4]? == some 33 && check g bs && (validate bs).isSome)
  for (ns,expected) in cases do
    require s!"{label}: admissible inputs" (ns.length == g.widths.length &&
      (ns.zip g.widths).all fun (a,w) => a < 2^w)
    let src := sourceResult g ns
    let tgt := result bs ns
    require s!"{label} {ns}: BIR {src}, Wasm {tgt}, expected {expected}"
      (src == some expected && tgt == src)
  if external then tools label bs cases arithmetic

def tests : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  for label in ["mul","sub"] do
    compareRuns external label [([s32],FP.f32.nan),([0x80000000],0x80000000),([1],1)] (some .f32)
  for label in ["add","div"] do
    compareRuns external label [([s64],FP.f64.nan),([0x8000000000000000],0x8000000000000000),
      ([one64],one64)] (some .f64)
  compareRuns external "sat" [([s64],0),([FP.f64.infinity],127),([0xfff0000000000000],128),
    ([0xbffc000000000000],255),([0x4060000000000000],127)]
  compareRuns external "widen" [([128],0xc3000000),([255],0xbf800000),([127],0x42fe0000)]
  compareRuns external "sign" [([s64],0xfff0000000000123),([0],0x8000000000000000),
    ([0xfff8000000000123],0xfff8000000000123)]
  compareRuns external "rounded" [([s64],FP.f32.nan),([0xbffc000000000000],0xc0000000),
    ([0x8000000000000000],0x80000000)] (some .f32)
  compareRuns external "choose" [([one32,s32],s32),([s32,one32],one32),([0,0x80000000],0x80000000),
    ([one32,0x40000000],one32)]
  compareRuns external "ordered" [([0x4c000000,0xcc000000,one32,0],one32),
    ([0x4c000000,one32,0xcc000000,0],0),([s32,0,one32,1],FP.f32.nan),
    (List.replicate 4 0x80000000,0x80000000)] (some .f32)
  -- The constant 1.0 in lane two also passes the positive mask.
  compareRuns external "scale_probe" [([one64,0xc000000000000000],0x4000000000000000),
    ([0xbff0000000000000,one64],0x4008000000000000),
    ([s64,one64],FP.f64.nan),([one64,one64],0x4018000000000000)] (some .f64)
  compareRuns external "simd" [([0x40800000],0x42000000),([0x3e800000],0x40800000),
    ([0x80000000],0x80000000),([0xbf800000],FP.f32.nan),([s32],FP.f32.nan)] (some .f32)
  require "Wasm arithmetic choices, exact transport, order and lane controls"
    (alternative && elisions && scalarChanged && quietCopy && quietCast && quietNeg && quietAbs &&
     quietSelect && maskChanged && reassociated && laneChanged && relaxed)
  let via := if external then " with WABT and V8" else ""
  IO.println s!"Checked Wasm floats: 12 v33 entries, exact bits, arithmetic choices, masks and ordered folds{via}"

end Checks.Wasm.Float
