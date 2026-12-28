import Checks.SafetyPlans
import Checks.Arrays
import Lean.Data.Json

/- Exercise the consumer on a fresh strict link. Read the selected sites
   from the ordinary review, independently of the serialized candidate. -/
namespace Checks.SafetyPlans
open Oath.BIR.Generic

private def selected (text : String) (inferred : Bool) : Except String (List Site) := do
  let report ← Lean.Json.parse text
  unless (← report.getObjValAs? String "verdict") == "PROVED" do throw "incomplete review"
  let review ← report.getObjVal? "safety"
  let rows ← review.getObjValAs? (List Lean.Json) (if inferred then "inferred" else "checked")
  rows.mapM fun row => do
    let site ← if inferred then pure row else row.getObjVal? "site"
    return ⟨← site.getObjValAs? Nat "definition",← site.getObjValAs? Nat "block",
      ← site.getObjValAs? Nat "instruction"⟩

private def bytes (file : System.FilePath) (limit := Oath.Frame.maxBytes) : IO (List Nat) := do
  return (← Oath.Frame.readFile file limit).data.toList.map UInt8.toNat

private structure Sample where
  name : String
  input : Datum
  result : Nat
  visits : Nat
  inferred : Bool
  guards : List String
  setup : List String := []

private def operation : Action → String
  | .guard (.arithmetic ..) _ => "arithmetic"
  | .guard (.load ..) _ => "load"
  | .guard (.store ..) _ => "store"
  | .guard (.bufGet ..) _ => "get"
  | .guard (.bufSet ..) _ => "set"
  | .guard (.bufPop ..) _ => "pop"
  | .length .. => "length"
  | .bufLen .. => "bufLen"
  | .fill .. => "repeat"
  | .resize (.filled ..) => "filled"
  | .resize (.push ..) => "push"
  | .resize (.truncate ..) => "truncate"
  | _ => ""

-- Follow the machine through the actual loop, including the backedge.
-- Requiring a return also catches a transfer that merely stops execution.
private def runs (ex : Sample) (p : Safety.FrameCode) (sites : List Site) : Bool := Id.run do
  let mut state := Arrays.start p.entry [ex.input]
  let mut seen := []
  let mut ops := []
  for _ in [:512] do
    match state.1 with
    | .run s =>
      let some i := fetch p.code (point s) | return false
      ops := operation i.action :: ops
      if point s ∈ sites then seen := point s :: seen
      let some next := Multisite.tick p.code state | return false
      state := next
    | .stop _ (.returned (.word v)) =>
      return v == ex.result && sites.all (fun k => seen.count k == ex.visits) &&
        ex.setup.all fun op => ops.contains op
    | .stop .. => return false
  return false

private def linked (root : System.FilePath) (lean blood : String) (ex : Sample) : IO Unit := do
  let dir := root / ex.name
  let out ← IO.Process.output {cmd := blood, args := #["goals","Checks/safety.blood",s!"demo.{ex.name}",
      "--safety","--json","--plan-out",dir.toString]}
  require s!"{ex.name} plan export: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let sites ← IO.ofExcept (selected out.stdout ex.inferred)
  let bir := dir / "original.bir"
  let file := dir / "safety.plan"
  let src ← bytes bir V31.maxWireBytes
  let candidate ← bytes file
  let some p := (V31.decodeModule src).bind Safety.recover | throw (IO.userError s!"{ex.name} entry")
  let some pl := Safety.decodePlan p candidate | throw (IO.userError s!"{ex.name} plan")
  let guards := sites.filterMap fun k => (fetch p.code k).map (fun i => operation i.action)
  require s!"{ex.name}: selected operations and guard modes {guards}"
    (guards == ex.guards && pl.inferred == ex.inferred && Safety.check p sites pl)
  require s!"{ex.name}: concrete visits and result"
    (runs ex p sites && runs ex {p with code := rewrite p.code sites} sites)
  require s!"{ex.name}: wrong mode, selection, layout or framing"
    (!Safety.check p sites {pl with inferred := !pl.inferred} &&
      !Safety.check p sites.tail pl && (Safety.decodePlan p candidate.dropLast).isNone &&
      (Safety.decodePlan p (candidate ++ [0])).isNone &&
      (Safety.decodePlan p (candidate.set 1 0)).isNone)
  if ex.visits > 1 then
    require s!"{ex.name}: live differences" (pl.heads.any (fun h => !h.differences.isEmpty))
  if ex.inferred || ex.name == "fold_view" then
    let weak := pl.heads.map fun h =>
      {h with differences := h.differences.map fun d => {d with gap := 0}}
    require s!"{ex.name}: a non-strict bound cannot discharge the index"
      (!Safety.check p sites {pl with heads := weak})
  let args := #["--safety-plan",bir.toString,file.toString] ++
    (sites.map fun k => s!"{k.definition}.{k.block}.{k.pc}").toArray
  let pass ← IO.Process.output {cmd := lean,args}
  require s!"{ex.name} plan CLI: {pass.stdout} {pass.stderr}"
    (pass.exitCode == 0 && pass.stdout.startsWith "CHECKED safety plan")
  if ex.name == "fold_words" || ex.name == "fold_view" then
    let fail ← IO.Process.output {cmd := lean,args := if sites.length > 1 then args.pop else args.push "0.0.0"}
    require s!"{ex.name} CLI selection: {fail.stderr}"
      (fail.exitCode == 1 && fail.stderr.startsWith "REJECTED (safety plan)")
    let some k := sites.head? | throw (IO.userError "missing target")
    let some i := fetch p.code k | throw (IO.userError "missing guard")
    let .guard c .checked := i.action | throw (IO.userError "expected checked guard")
    let promoted := i.fields.foldl (fun bs f => bs.set f.first c.tags.2) src
    require s!"{ex.name}: altered original still decodes, old selection refused"
      (i.fields.length == c.roles.length && (V31.decode promoted).isSome &&
        !Safety.validate promoted candidate sites)
  IO.println s!"Checked linked {ex.name}: {guards}, {ex.visits} visits per site"

def tests (r : Runner) : IO Unit := do
  require "scalar loop: two concrete visits and an inductive cut"
    (Safety.check (loop false) targets plan && visit 12 == visit 24 && visit 24 == some ⟨0,2,5⟩)
  require "scalar loop: stale difference and missing backedge"
    (!Safety.check (loop true) targets plan &&
     !Safety.check (loop false) targets {plan with heads := cuts 254})
  let some (lean,blood) := r.executables | return
  let samples : List Sample :=
    [⟨"fold_words",.word 0,32,16,false,["arithmetic","arithmetic"],[]⟩,
     ⟨"fold_array",.word 19,0,16,false,["arithmetic","store","load"],["repeat"]⟩,
     ⟨"fold_slice",.slice 64 [1,2,4],7,3,true,["load"],["length"]⟩,
     ⟨"fold_view",.slice 8 [1,2,4],7,3,false,["load"],["length"]⟩,
     ⟨"fold_vec",.word 3,7,3,true,["set","get"],["filled","bufLen"]⟩,
     ⟨"resize_vec",.word 3,26,1,false,["pop","get"],["filled","push","truncate"]⟩]
  for ex in samples do linked r.dir lean blood ex

end Checks.SafetyPlans
