import Checks.SafetyPlans
import Lean.Data.Json

/- Exercise the consumer on a fresh strict link. Read the selected sites
   from the ordinary review, independently of the serialized candidate. -/
namespace Checks.SafetyPlans
open Oath.BIR.Generic

private def selected (text : String) : Except String (List Site) := do
  let review ← (← Lean.Json.parse text).getObjVal? "safety"
  let rows ← review.getObjValAs? (List Lean.Json) "checked"
  rows.mapM fun row => do
    let site ← row.getObjVal? "site"
    return ⟨← site.getObjValAs? Nat "definition",← site.getObjValAs? Nat "block",
      ← site.getObjValAs? Nat "instruction"⟩

private def bytes (file : System.FilePath) : IO (List Nat) := do
  return (← Oath.Frame.readFile file).data.toList.map UInt8.toNat

private def visitsEach (p : Safety.FrameCode) (sites : List Site) : Bool := Id.run do
  let mut state := Scalars.start p.entry [0] .frozen
  let mut seen := []
  for _ in [:512] do
    match state.1 with
    | .run s =>
      if point s ∈ sites then seen := point s :: seen
      let some next := Multisite.tick p.code state | return false
      state := next
    | .stop _ (.returned (.word _)) => return sites.all (fun k => seen.count k > 1)
    | .stop .. => return false
  return false

def tests (r : Runner) : IO Unit := do
  require "scalar loop: two concrete visits and an inductive cut"
    (Safety.check (loop false) targets plan && visit 12 == visit 24 && visit 24 == some ⟨0,2,5⟩)
  require "scalar loop: stale difference and missing backedge"
    (!Safety.check (loop true) targets plan &&
     !Safety.check (loop false) targets {plan with heads := cuts 254})
  let some (lean,blood) := r.executables | return
  let dir := r.dir / "scalar-plan"
  let out ← IO.Process.output {cmd := blood, args := #["goals","Checks/safety.blood","demo.fold_words",
      "--safety","--json","--plan-out",dir.toString]}
  require s!"scalar plan export: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let sites ← IO.ofExcept (selected out.stdout)
  let bir := dir / "original.bir"
  let file := dir / "safety.plan"
  let src ← bytes bir
  let candidate ← bytes file
  let some p := (V31.decodeModule src).bind Safety.recover | throw (IO.userError "scalar entry")
  let some pl := Safety.decodePlan p candidate | throw (IO.userError "scalar plan")
  require "linked loop: checked sites, difference, concrete revisits"
    (sites.length == 2 && pl.heads.any (fun h => !h.differences.isEmpty) &&
      Safety.validate src candidate sites && visitsEach p sites)
  let args := #["--safety-plan",bir.toString,file.toString] ++
    (sites.map fun k => s!"{k.definition}.{k.block}.{k.pc}").toArray
  let pass ← IO.Process.output {cmd := lean,args}
  let fail ← IO.Process.output {cmd := lean,args := args.pop}
  require s!"scalar plan CLI: {pass.stdout} {pass.stderr} {fail.stderr}"
    (pass.exitCode == 0 && pass.stdout.startsWith "CHECKED scalar safety" &&
      fail.exitCode == 1 && fail.stderr.startsWith "REJECTED (scalar safety)")
  let some k := sites.head? | throw (IO.userError "missing target")
  let some i := fetch p.code k | throw (IO.userError "missing guard")
  let .guard c .checked := i.action | throw (IO.userError "expected checked arithmetic")
  let [field] := i.fields | throw (IO.userError "expected arithmetic field")
  let promoted := src.set field.first c.tags.2
  require "scalar plan: altered original still decodes, old selection refused"
    ((V31.decode promoted).isSome && !Safety.validate promoted candidate sites)
  require "scalar plan: truncated, trailing and unbound selection"
    (!Safety.validate src candidate.dropLast sites && !Safety.validate src (candidate ++ [0]) sites &&
      !Safety.validate src candidate sites.tail)
  IO.println "Checked linked scalar loop, relational plan, selected guards and refusals"

end Checks.SafetyPlans
