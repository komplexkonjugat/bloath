import Checks.Support
import Checks.Translator
import Oath.Source
import Lean.Data.Json

namespace Checks.Source.ScalarTests
open Oath.Source.Scalar
open Oath.BIR.Generic
open Oath.Source (Selection bytes)
set_option backward.match.sparseCases false

-- Follow actual packets. An open request, unproved annotation, other
-- exit kind or exhausted run can never pass as a scalar observation.
private def run (p : Code) : Nat → Config → Option Outcome
  | _,(.stop _ (.returned (.word v)),_) => some (.returned v)
  | _,(.stop _ .denied,_) => some .denied
  | _,(.stop _ (.trap k _ none),_) => some (.trap k)
  | n+1,(.run s,w) =>
    match (dispatch p (.run s,w) : Packets.Op (.run s)) with
    | .tick c m => run p n (c,{w with memory := m})
    | _ => none
  | _,_ => none

private def input (xs : List Nat) : Inputs := fun i => xs[i]?.getD 0

private def observe (id : Nat) (f : Function) (p : Code) (xs : List Nat) (mode : Oath.BIR.Mode) :=
  run p 256 (entry id f (input xs) {memory := .empty,mode})

private def casesFor : String → List (List Nat × Outcome)
  | "ordered" => [([255,0],.trap 0),([23,0],.trap 1),([8,2],.returned 13)]
  | "choose" => [([1,16,1],.trap 2),([2,16,0],.returned 3),([0,16,1],.returned 1),([3,1,1],.returned 6)]
  | "signed" => [([128,0],.trap 0),([127,0],.trap 1),([5,3],.returned 254),([255,2],.returned 1)]
  | "mix" => [([2^64-1,1],.returned (2^64-4)),([4,3],.returned 18)]
  | "narrow" => [([0],.returned (2^32-1)),([128],.returned 127)]
  | "guarded" => [([0],.returned 7),([3],.returned 7),([6],.returned 9)]
  | "clauses" => [([0],.denied),([1],.returned 1),([255],.returned 255)]
  | "gate" => [([0],.denied),([2],.trap 8),([99],.returned 99),([100],.trap 5)]
  | "check" => [([0],.returned 0),([1],.trap 8)]
  | _ => []

private def edit (p : Code) (block pc : Nat) (act : Action) : Code :=
  p.map fun (k,i) => if k.block == block && k.pc == pc then (k,{i with action := act}) else (k,i)

private def mutations (name : String) (p : Code) (l : Layout) (f : Function) : IO Unit := do
  let bad := fun label q => require s!"{name}: {label}" (!validates q l f)
  let u := Integer.mk 8 false
  let change := fun b i a => edit p b i a
  match name with
  | "ordered" =>
    -- Exchange the two independent computations, including their loads
    -- and stores. All registers are defined and both checks still run.
    let order := [4,5,6,7,0,1,2,3,8,9,10,11]
    let swapped ← p.mapM fun (k,_) => do
      let some i := fetch p {k with pc := order[k.pc]?.getD k.pc} | throw (IO.userError "ordered pc")
      return (k,i)
    bad "reordered checks" swapped
    require "division wins after permutation"
      (observe l.entry f swapped [255,0] .contract == some (.trap 1))
    bad "checked to wrapping" (change 0 2 (.binary 2 u 5 1 0))
    bad "unjustified proved" (change 0 2 (.guard (.arithmetic 2 u .add 1 0) .proved))
    bad "temporary substituted" (change 0 8 (.copy (.reg 6) (.slot 3) false))
    bad "literal substituted" (change 0 0 (.literal 0 2))
  | "guarded" =>
    let eager := edit (change 0 3 (.jump 4)) 4 2 (.guard (.arithmetic 5 u .div 3 4) .checked)
    bad "eager RHS" eager
    require "eager division faults on zero" (observe l.entry f eager [0] .contract == some (.trap 1))
    bad "reversed condition" (change 0 3 (.branch 2 4 3))
  | "gate" =>
    bad "dropped requires" (change 0 3 (.jump 1))
    bad "dropped assertion" (change 1 4 (.jump 2))
    bad "dropped ensures" (change 3 5 (.jump 4))
    bad "weakened ensures" (change 3 4 (.binary 12 u 24 11 10))
    bad "changed assertion failure" (change 6 0 (.trap 5))
    bad "changed requires failure" (change 5 0 (.trap 8))
  | "signed" =>
    bad "signedness" (change 0 4 (.guard (.arithmetic 4 u .rem 2 3) .checked))
    bad "wrapping negation" (change 0 1 (.negWrap 1 ⟨8,true⟩ 0))
  | "narrow" =>
    bad "cast width" (change 0 2 (.cast 2 ⟨8,true⟩ ⟨32,true⟩ 1))
    bad "cast sign" (change 0 2 (.cast 2 u ⟨16,true⟩ 1))
  | "mix" =>
    bad "wrapping to checked" (change 0 2 (.guard (.arithmetic 2 ⟨64,false⟩ .add 0 1) .checked))
  | "choose" => bad "incorrect shift amount" (change 4 3 (.guard (.arithmetic 8 ⟨16,false⟩ .shl 7 7) .checked))
  | "clauses" => bad "bypassed precondition" (change 6 1 (.jump 7))
  | "check" => bad "changed Boolean" (change 0 2 (.branch 0 1 2))
  | _ => throw (IO.userError "unexpected scalar fixture")

private def verify (s : Selection) (name : String) (data : List Nat) : IO Unit := do
  require s!"{name}: selected lowering" (check s data)
  let some f := source s | throw (IO.userError "scalar resolution")
  let some m := V31.decodeModule data | throw (IO.userError "scalar v33")
  let some l := layout s f m | throw (IO.userError "scalar layout")
  for (xs,expected) in casesFor name do
    for mode in [Oath.BIR.Mode.contract,.frozen] do
      let want := if mode == .frozen && expected == .denied then Outcome.trap 4 else expected
      let result := f.eval mode (input xs)
      let actual := observe m.entry f m.image.code xs mode
      require s!"{name} {xs} {repr mode}: source {repr result}, BIR {repr actual}, expected {repr want}"
        (xs.length == f.params.length && result == some want && actual == result)
  mutations name m.image.code l f

-- A refutation is emitted only after blood.eval has reproduced the
-- reported trap. Use the actual witness to check both interpreters.
private def witness (s : Selection) (data : List Nat) (report : String) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse report)
  let c ← IO.ofExcept (j.getObjVal? "counterexample")
  let args ← IO.ofExcept (c.getObjValAs? (List Lean.Json) "input")
  let xs ← IO.ofExcept (args.mapM (·.getObjValAs? Nat "value"))
  let tag ← IO.ofExcept (c.getObjValAs? String "trap")
  let tags := ["integer_overflow","division_by_zero","shift_out_of_bounds","bounds_check",
    "requires_violation","ensures_violation","arena_out_of_memory","step_budget_exceeded","assertion_failed"]
  let some f := source s | throw (IO.userError "scalar witness")
  let some m := V31.decodeModule data | throw (IO.userError "scalar witness link")
  let want := some (Outcome.trap (tags.idxOf tag))
  require s!"blood.eval {xs} {tag}" (tags.contains tag && xs.length == f.params.length &&
    f.eval .contract (input xs) == want && observe m.entry f m.image.code xs .contract == want)

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let bin : System.FilePath := "../build/bin/bloath"
  let cmd ← match ← IO.getEnv "OATH_BLOOD" with
    | some path => pure (some path)
    | none => pure (if ← bin.pathExists then some bin.toString else none)
  let examples := ["ordered","choose","signed","narrow","mix","guarded","gate","check","clauses"]
  for name in examples do
    let clauses := name == "clauses"
    let file := if clauses then (dir / "guarded.blood").toString else "Checks/source/scalars.blood"
    if clauses then
      -- Opt the shared compiler fixture into this live proof only.
      let text ← IO.FS.readFile "Checks/guarded.blood"
      IO.FS.writeFile file (text.replace "pub fn guarded" "@oath\npub fn guarded")
    let fn := if clauses then "demo.guarded" else "scalar." ++ name
    let path := (fn.splitOn ".").map bytes
    let b ← IO.FS.readBinFile file
    let s : Selection := ⟨.linux64,⟨[],path⟩,[],[("input.blood",b.data.toList.map UInt8.toNat)]⟩
    let frozen ← faultBytes s!"source/{name}"
    verify s name frozen
    if let some tool := cmd then
      let out := (dir / name).toString
      let safety := ["mix","guarded","narrow"].contains name
      let args := if safety then #["goals",file,fn,"--safety","--json","--plan-out",out]
        else if clauses then #["prove",file,fn,"--json","--emit-bir","--out",out ++ ".okp"]
        else #["refute",file,fn,"--json","--emit-bir","--out",out ++ ".ocv"]
      let result ← IO.Process.output {cmd := tool,args}
      require s!"scalar link {fn} {result.stderr} {result.stdout}"
        (result.exitCode == (if safety || clauses then 0 else 1))
      let data ← IO.FS.readBinFile (out ++ (if safety then "/original.bir" else ".bir"))
      let wire := data.data.toList.map UInt8.toNat
      verify s name wire
      if !safety && !clauses then witness s wire result.stdout
  IO.println s!"Checked {examples.length} scalar lowerings in both modes, live links: {cmd.isSome}"

end Checks.Source.ScalarTests
