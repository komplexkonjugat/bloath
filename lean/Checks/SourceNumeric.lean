import Checks.Runner
import Checks.Translator
import Oath.Source

namespace Checks.Source.NumericTests
open Oath.Source.Numeric
open Oath.Source (Selection bytes)
open Oath.BIR.Generic (Action Code Config Exit dispatch fetch)
set_option backward.match.sparseCases false

inductive Result where
  | word (bits : Nat)
  | trap (kind origin : Nat)
  | denied
  deriving BEq, Repr

private def observation : Exit → Option Result
  | .returned (.word a) => some (.word a)
  | .trap k (some site) none => some (.trap k site)
  | .denied => some .denied
  | _ => none

private def run (p : Code) : Nat → Config → Option Result
  | _,(.stop _ e,_) => observation e
  | n+1,(.run s,w) =>
    match (dispatch p (.run s,w) : Oath.BIR.Generic.Packets.Op (.run s)) with
    | .tick c m => run p n (c,{w with memory := m})
    | _ => none
  | 0,_ => none

-- A scalar occupies one argument. The four words for total are the
-- successive lanes of one argument. Expectations are raw encodings.
private def inputs (name : String) (xs : List Nat) : Inputs := fun i lane =>
  xs[if name == "total" then lane else i]?.getD 0

private def casesFor : String → List (List Nat × Result)
  | "arithmetic" => [([0x40400000,0x3f800000],.word 0x41000000),
      ([0x3f800000,0],.word 0x7f800000),([0x7f800001,1],.word 0x7fc00000)]
  | "math" => [([0xc010000000000000],.word 0x4028000000000000),
      ([0x4010000000000000],.word 0xbff5555555555555),([0],.word 0x7ff8000000000000)]
  | "casts" => [([0xffffffff,0],.word 65535),([0x80000000,0],.word 32768),
      ([0,2^64-1],.word 32767),([0xfeffffff,0x1000000],.word 0)]
  | "unsigned" => [([0x7ff0000000000001],.word 0),([0x7ff0000000000000],.word 0xffffffff),
      ([0xbff0000000000000],.word 0),([0x400c000000000000],.word 3)]
  | "signs" => [([0x7ff000000000002a],.word 0xfff000000000002a),
      ([0xfff8abcdef000001],.word 0xfff8abcdef000001),([0],.word 0x8000000000000000)]
  | "admit" => [([0x40800000],.word 0x40000000),([0],.denied),([0x7fc00001],.denied)]
  | "clamp" => [([0x80000000,0,1],.word 0x80000000),([1,2,3],.word 2),
      ([3,1,2],.word 2),([0x7f800001,0,1],.word 0x7f800001),([1,2,0],.denied)]
  | "lesser" => [([0,0x80000000],.word 0x80000000),([0x7f800001,2],.word 2),
      ([3,0x7fc00001],.word 3),([1,2],.word 1)]
  | "greater" => [([0x8000000000000000,0],.word 0),([0x7ff0000000000001,2],.word 2),
      ([3,0x7ff8000000000001],.word 3),([2,1],.word 2)]
  | "nearest" => [([0x3effffff],.word 0),([0xbeffffff],.word 0x80000000),
      ([0xc0200000],.word 0xc0400000),([0x40200000],.word 0x40400000)]
  | "compare" => [([0,0x8000000000000000],.word 1),([0,1],.word 1),
      ([1,0],.word 0),([0x7ff8000000000042,0],.word 0)]
  | "neutral" => (List.range 4).flatMap fun i =>
      [([0x7f800001,i],.word 0x7fc00000),([0x80000000,i],.word 0x80000000)]
  | "lanes" => [([0x3f800000,0xc0000000,0x40400000,0xc0800000,0x40000000],.word 0x40000000),
      ([0x80000000,0x80000000,0x80000000,0x80000000,0x3f800000],.word 0x80000000)]
  | "pairs" => [([0x4008000000000000,0x3ff0000000000000],.word 0x4010000000000000),
      ([0x3ff0000000000000,0x4000000000000000],.word 0x401c000000000000)]
  | "small" => [([0x3f800000,0x40000000],.word 0x40800000),([0x7f800001,1],.word 2)]
  | "wide" => [([0x40400000,0x40000000],.word 0x41400000),([0,0],.word 0)]
  | "total" =>
    -- (((2^54 + 1) - 2^54) + 1) = 1. Pairwise summation gives 0.
    let one := 0x3ff0000000000000
    [([0x4350000000000000,one,0xc350000000000000,one],.word one),
     (List.replicate 4 0x8000000000000000,.word 0x8000000000000000),
     ([0,0,0,0xfff0000000000001],.word 0x7ff8000000000000)]
  | "ordered" => [([255,0],.trap 0 1),([2,0],.trap 1 5),([8,2],.word 13)]
  | "gate" => [([0],.denied),([2],.trap 8 7),([100],.trap 5 3),([99],.word 99)]
  | _ => []

private def edit (p : Code) (block pc : Nat) (a : Action) : Code :=
  p.map fun (k,i) => if k.block == block && k.pc == pc then (k,{i with action := a}) else (k,i)

private def mutations (name : String) (p : Code) (l : Layout) (f : Function) : IO Unit := do
  let bad := fun label q => require s!"numeric {name}: {label}" (!validates q l f)
  let change := fun pc a => edit p 0 pc a
  let observe := fun q xs => run q 256 (entry l.entry f (inputs name xs) {memory := .empty,mode := .contract})
  match name with
  | "arithmetic" => bad "add became subtract" (change 2 (.fp (.reg 2) (.binary .f32 17 0 1)))
  | "math" => bad "floor became trunc" (change 6 (.fp (.reg 5) (.math .f64 4 4)))
  | "casts" =>
    bad "signed input" (change 1 (.fp (.reg 1) (.fromInt .f32 ⟨32,false⟩ 0)))
    bad "widening direction" (change 2 (.fp (.reg 2) (.convert .f64 .f32 1)))
    bad "output width" (change 7 (.fp (.reg 7) (.toInt .f32 ⟨8,true⟩ 6)))
    bad "output sign" (change 7 (.fp (.reg 7) (.toInt .f32 ⟨16,false⟩ 6)))
  | "clamp" => bad "dropped precondition" (change 3 (.jump 1))
  | "neutral" =>
    for ((b,pc,d,x),kind) in [(2,2,7,6),(6,2,16,15),(10,2,25,24),(12,3,31,30)].zipIdx do
      let erased := edit p b pc (.fp (.reg d) (.move .f32 (.reg x) false))
      bad s!"erased arithmetic {kind}" erased
      require "erasure retains signaling bits" (observe erased [0x7f800001,kind] == some (.word 0x7f800001))
  | "lanes" =>
    let lane := fun d op => Action.simd (.reg d) ⟨.f32,4⟩ op []
    bad "array permutation" (change 4 (.array 4 (some 32) [1,0,2,3]))
    bad "omitted array conversion" (change 5 (.copy (.reg 5) (.reg 4) false))
    bad "changed splat" (change 8 (lane 7 (.splat 3)))
    bad "changed binary" (change 10 (lane 9 (.binary 19 8 7)))
    bad "reversed mask" (change 14 (lane 12 (.binary 23 10 11)))
    bad "swapped select" (change 19 (lane 16 (.select 13 15 14)))
    bad "unselected sum" (change 20 (lane 17 (.reduceAdd 15)))
  | "total" => bad "lane count" (change 1 (.simd (.reg 1) ⟨.f64,2⟩ (.reduceAdd 0) []))
  | "ordered" =>
    let order := [4,5,6,7,0,1,2,3]
    let swapped ← p.mapM fun (k,_) => do
      let some i := fetch p {k with pc := order[k.pc]?.getD k.pc} | throw (IO.userError "ordered pc")
      return (k,i)
    bad "first fault" swapped
    require "division moved before overflow" (observe swapped [255,0] == some (.trap 1 5))
  | "gate" =>
    bad "fault origin" (p.map fun (k,i) =>
      if k.block == 6 then (k,{i with origin := some 3}) else (k,i))
  | _ => pure ()

private def verify (s : Selection) (name : String) (wire : List Nat) : IO Unit := do
  require s!"numeric lowering {name}" (check s wire)
  let some f := source s | throw (IO.userError "numeric resolution")
  let some m := Oath.BIR.Generic.V31.decodeModule wire | throw (IO.userError "numeric v33")
  let some l := layout s f m | throw (IO.userError "numeric signature")
  require s!"numeric observations for {name}" (!(casesFor name).isEmpty)
  for (xs,expected) in casesFor name do
    let x := inputs name xs
    for mode in [Oath.BIR.Mode.contract,.frozen] do
      let want := if mode == .frozen && expected == .denied then Result.trap 4 0 else expected
      let src := (f.body.canonical mode {inputs := x}).bind observation
      let bir := run m.image.code 256 (entry m.entry f x {memory := .empty,mode})
      require s!"numeric {name} {xs} {repr mode}: source {repr src}, BIR {repr bir}, expected {repr want}"
        (src == some want && bir == src)
  mutations name m.image.code l f

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let bin : System.FilePath := "../build/bin/blood-oath"
  let cmd ← match ← IO.getEnv "OATH_BLOOD" with
    | some path => pure (some path)
    | none => pure (if ← bin.pathExists then some bin.toString else none)
  let scalars := ["arithmetic","math","casts","unsigned","signs","clamp","lesser","greater",
    "nearest","admit","compare","neutral"]
  let vectors := ["lanes","pairs","wide","small","total"]
  let examples := scalars ++ vectors ++ ["ordered","gate"]
  for name in examples do
    let fault := ["ordered","gate"].contains name
    let path := if fault then "source/scalars" else
      if vectors.contains name then "source/numeric/lanes" else "source/numeric/values"
    let file := s!"Checks/{path}.blood"
    let ns := if fault then "scalar" else "numbers"
    let b ← IO.FS.readBinFile file
    let s : Selection := ⟨.linux64,⟨[],[bytes ns,bytes name]⟩,[],[("input.blood",b.data.toList.map UInt8.toNat)]⟩
    let frozen ← faultBytes (if fault then s!"source/{name}" else s!"source/numeric/{name}")
    verify s name frozen
    if let some tool := cmd then
      let out := (dir / name).toString
      let fn := s!"{ns}.{name}"
      let args := if fault then #["refute",file,fn,"--json","--emit-bir","--out",out ++ ".ocv"]
        else #["goals",file,fn,"--safety","--json","--plan-out",out]
      let result ← IO.Process.output {cmd := tool,args}
      require s!"numeric link {fn} {result.stderr} {result.stdout}" (result.exitCode == (if fault then 1 else 0))
      let data ← IO.FS.readBinFile (out ++ (if fault then ".bir" else "/original.bir"))
      verify s name (data.data.toList.map UInt8.toNat)
  IO.println s!"Checked {examples.length} numeric lowerings in both modes, live links: {cmd.isSome}"

end Checks.Source.NumericTests
