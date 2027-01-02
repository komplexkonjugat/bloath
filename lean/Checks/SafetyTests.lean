import Checks.SafetyPlans
import Checks.Arrays
import Checks.Translator
import Oath.BIR.Files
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
  let extra := if inferred then (review.getObjValAs? (List Lean.Json) "premises").toOption.getD [] else []
  let sites ← ((← rows.mapM (·.getObjVal? "site")) ++ extra).mapM fun site => do
    return Site.mk (← site.getObjValAs? Nat "definition") (← site.getObjValAs? Nat "block")
      (← site.getObjValAs? Nat "instruction")
  return sites.mergeSort (fun a b => decide (Safety.earlier a b))

private def bytes (file : System.FilePath) (limit := Oath.BIR.Files.maxBytes) : IO (List Nat) := do
  return (← Oath.BIR.Files.readFile file limit).data.toList.map UInt8.toNat

private structure Run where
  inputs : List Datum
  result : Nat
  visits : List Nat

private structure Sample where
  name : String
  inferred : Bool
  guards : List String
  runs : List Run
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
  | .drop .. => "drop"
  | .array .. => "array"
  | .simd _ _ (.fromArray _) _ => "from_array"
  | .simd _ _ (.reduceAdd _) _ => "reduce_add"
  | .fp _ (.bitcast ..) => "bitcast"
  | .fp _ (.fromInt ..) => "fromInt"
  | .fp _ (.toInt ..) => "toInt"
  | .fp _ (.convert ..) => "convert"
  | .direct .. => "call"
  | .make _ (.record _) _ => "record"
  | .make _ .tuple _ => "tuple"
  | .update .. => "update"
  | .extract .. => "extract"
  | .enumTag .. => "tag"
  | .switch .. => "switch"
  | .variantRead .. => "payload"
  | _ => ""

-- Follow the machine through the actual loop, including the backedge.
-- Requiring a return also catches a transfer that merely stops execution.
private def runs (ex : Run) (setup : List String) (p : Safety.FrameCode) (sites : List Site)
    (alternative : Option Nat := none) : Bool := Id.run do
  let mut state := Arrays.start p.entry ex.inputs
  let mut seen := []
  let mut ops := []
  let mut chosen := false
  for _ in [:512] do
    match state.1 with
    | .run s =>
      let some i := fetch p.code (point s) | return false
      ops := operation i.action :: ops
      if point s ∈ sites then seen := point s :: seen
      if let some b := alternative then
        if let .simd d t (.reduceAdd x) _ := i.action then
          let some (.word v) := t.eval s (.reduceAdd x) | return false
          unless t.count ≥ 2 && v == t.format.nan && b < 2^t.format.width &&
              t.format.nan ≤ t.format.mag b do return false
          state := (.run (s.write d (.word b)),state.2)
          continue
        if let .guard (.arithmetic _ _ .div _ y) _ := i.action then
          unless word s y == some b do return false
          chosen := true
      let some next := Multisite.tick p.code state | return false
      state := next
    | .stop _ (.returned (.word v)) =>
      return v == ex.result && sites.map (fun k => seen.count k) == ex.visits &&
        chosen == alternative.isSome && setup.all fun op => ops.contains op
    | .stop .. => return false
  return false

private def changedResult (pl : Safety.Plan) (k : Site) (z : Safety.Interval) : Safety.Plan :=
  {pl with results := pl.results.modify k.block (fun row => row.set k.pc z)}

-- Change one annotation or one decoded original instruction, keeping
-- the other half of the check fixed.
private def effects (p : Safety.FrameCode) (pl : Safety.Plan) (sites : List Site)
    (ex : Sample) : IO Unit := do
  for (k,i) in p.code do
    if k.definition != p.entry then continue
    match i.action with
    | .simd _ t (.reduceAdd _) _ =>
      let n := t.format.nan
      require s!"{ex.name}: fabricated canonical payload"
        (!Safety.check p sites (changedResult pl k ⟨n,n⟩))
      if ex.setup.contains "bitcast" then
        for b in [n+1,t.format.signBit+n+1] do
          require s!"{ex.name}: chosen payload survives bitcast, store and reload"
            (ex.runs.all fun r => runs r ex.setup p sites (some b))
    | .direct .. =>
      require s!"{ex.name}: unverified helper or invented return range"
        (!Safety.check {p with readOnly := []} sites pl &&
          !Safety.check p sites (changedResult pl k ⟨1,2^64-1⟩))
      let opened := p.code.map fun (j,row) =>
        (j,if j.definition == p.entry then row else {row with action := .effect []})
      require s!"{ex.name}: external reply in the helper" (!Safety.check {p with code := opened} sites pl)
    | .variantRead dst decl x tag j bytes =>
      let wrong := p.code.map fun (q,row) =>
        (q,if k == q then {row with action := .variantRead dst decl x (1-tag) j bytes} else row)
      require s!"{ex.name}: inactive payload" (!Safety.check {p with code := wrong} sites pl)
      if ex.name == "active" then
        let some (.copy (.reg earlier) ..) := (fetch p.code ⟨p.entry,0,0⟩).map Instruction.action
          | throw (IO.userError "missing initial enum load")
        let .reg r := x | throw (IO.userError "expected register payload")
        require "register payload after reload" (r != earlier)
        -- Move both the projection and its demand to a different register
        -- of the same type. The switch edge must fail to establish it.
        let other := Oath.BIR.Loc.reg earlier
        let moved := p.code.map fun (q,row) =>
          (q,if k == q then {row with action := .variantRead dst decl other tag j bytes} else row)
        let demands := p.details.modify k.block (·.map fun (_,info) => (other,info))
        require "untagged register" (!Safety.check {p with code := moved, details := demands} sites pl)
    | .switch x cases fallback =>
      let wrong := p.code.map fun (q,row) =>
        (q,if k == q then {row with action := .switch x (cases.map fun (v,b) => (v+1,b)) fallback} else row)
      require s!"{ex.name}: wrong incoming discriminant" (!Safety.check {p with code := wrong} sites pl)
    | _ => pure ()

private def linked (root : System.FilePath) (lean blood : String) (ex : Sample) : IO Unit := do
  let dir := root / ex.name
  let out ← IO.Process.output {cmd := blood, args := #["goals","Checks/safety.blood",s!"demo.{ex.name}",
      "--safety","--json","--plan-out",dir.toString]}
  require s!"{ex.name} plan export: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let checked ← IO.ofExcept (selected out.stdout false)
  let inferred ← IO.ofExcept (selected out.stdout true)
  let sites := if ex.inferred then inferred else checked
  let bir := dir / "original.bir"
  let file := dir / "safety.plan"
  let src ← bytes bir V31.maxWireBytes
  let candidate ← bytes file
  let name := s!"oath_input:demo.{ex.name}"
  let some p := (V31.decodeModule src).bind (Safety.selectEntry · (name.toUTF8.data.toList.map UInt8.toNat))
    | throw (IO.userError s!"{ex.name} entry")
  let some pl := Safety.decodePlan p candidate | throw (IO.userError s!"{ex.name} plan")
  require s!"{ex.name}: complete original inventory"
    (checked == p.inventory false && inferred == p.inventory true && sites == p.primary)
  let edited := dir / "edited.bir"
  let extra := dir / "inferred.plan"
  require s!"{ex.name}: read-only selections do not edit"
    ((← edited.pathExists) == !checked.isEmpty && (← extra.pathExists) == p.mixed)
  if p.mixed then
    let some second := Safety.decodePlan p (← bytes extra) | throw (IO.userError "missing inferred plan")
    require s!"{ex.name}: disjoint original plans"
      (second.inferred && Safety.check p inferred second && !Safety.check p checked second &&
       !Safety.check p inferred pl && !Safety.check p inferred {second with sites := inferred.tail})
  let mut paths := ex.runs
  if ex.name == "active" then
    let [(_, .sum decl _)] := p.needs 0 | throw (IO.userError "missing linked enum declaration")
    let frozen ← faultBytes "source/active"
    let some prior := (V31.decodeModule frozen).bind (Safety.selectEntry · (name.toUTF8.data.toList.map UInt8.toNat))
      | throw (IO.userError "missing slot-based enum entry")
    require "slot projection and register projection validate the same plan"
      (prior.code.any (fun (_,i) => i.action matches .variantRead _ _ (.slot _) ..) &&
       Safety.check prior sites pl)
    paths := [⟨[.variant decl 0 [.word 18]],9,[1,0]⟩,⟨[.variant decl 1 [.word 18]],6,[0,1]⟩,
      ⟨[.variant decl 2 []],0,[0,0]⟩]
  let guards := sites.filterMap fun k => (fetch p.code k).map (fun i => operation i.action)
  require s!"{ex.name}: selected operations and guard modes {guards}"
    (guards == ex.guards && pl.inferred == ex.inferred && Safety.check p sites pl && !paths.isEmpty)
  for path in paths do
    let setup := if path.visits.any (· > 0) && ex.name == "active" then "payload" :: ex.setup else ex.setup
    require s!"{ex.name}: concrete visits {path.visits} and result {path.result}"
      (runs path setup p sites && runs path setup {p with code := rewrite p.code checked} sites)
  let other := if sites.isEmpty then [⟨p.entry,0,0⟩] else sites.tail
  require s!"{ex.name}: wrong mode, selection, layout or framing"
    (!Safety.check p sites {pl with inferred := !pl.inferred} &&
      !Safety.check p other pl && (sites.isEmpty || !Safety.check p [] {pl with sites := []}) &&
      (Safety.decodePlan p candidate.dropLast).isNone &&
      (Safety.decodePlan p (candidate ++ [0])).isNone &&
      (Safety.decodePlan p (candidate.set 1 (p.layout.slots+1))).isNone)
  if paths.any (fun r => r.visits.any (· > 1)) then
    require s!"{ex.name}: live differences" (pl.heads.any (fun h => !h.differences.isEmpty))
  if (ex.inferred && guards.any (· != "arithmetic")) || ex.name == "fold_view" then
    let weak := pl.heads.map fun h =>
      {h with differences := h.differences.map fun d => {d with gap := 0}}
    require s!"{ex.name}: a non-strict bound cannot discharge the index"
      (!Safety.check p sites {pl with heads := weak})
  if ex.name == "admitted" then
    let denied := Arrays.drive p.code 16 (Arrays.start p.entry [.word 0])
    require "entry requirement: rejection edge remains" (denied matches some (.stop _ .denied,_))
  effects p pl sites ex
  let head := #["--safety-plan",bir.toString,file.toString,"--entry",name]
  let change := if checked.isEmpty then #[] else #["--edited",edited.toString]
  let stock := if p.mixed then #["--inferred",extra.toString] else #[]
  let coords := (sites.map fun k => s!"{k.definition}.{k.block}.{k.pc}").toArray
  let args := head ++ change ++ stock ++ coords
  let pass ← IO.Process.output {cmd := lean,args}
  require s!"{ex.name} plan CLI: {pass.stdout} {pass.stderr}"
    (pass.exitCode == 0 && pass.stdout.startsWith "CHECKED safety plan")
  if ex.name == "fold_words" || ex.name == "fold_view" then
    require s!"{ex.name}: expected a mixed selection" p.mixed
    for bad in [args.set! 4 "oath_input:demo.helper",head ++ change ++ coords,
        head ++ change ++ #["--inferred",file.toString] ++ coords,head ++ stock ++ coords] do
      let reject ← IO.Process.output {cmd := lean,args := bad}
      require s!"{ex.name}: wrong consumer, missing or overlapping plan, or absent edit"
        (reject.exitCode == 1 && reject.stderr.startsWith "REJECTED (safety plan)")
    let fail ← IO.Process.output {cmd := lean,args := if sites.length > 1 then args.pop else args.push "0.0.0"}
    require s!"{ex.name} CLI selection: {fail.stderr}"
      (fail.exitCode == 1 && fail.stderr.startsWith "REJECTED (safety plan)")
    let some k := sites.head? | throw (IO.userError "missing target")
    let some i := fetch p.code k | throw (IO.userError "missing guard")
    let .guard c .checked := i.action | throw (IO.userError "expected checked guard")
    let some field := i.fields.head? | throw (IO.userError "missing edit field")
    let dst ← bytes edited V31.maxWireBytes
    let partialEdit := dst.set field.first c.tags.1
    require s!"{ex.name}: missing a checked edit or its ownership mirror"
      (partialEdit != dst && !Safety.replay (name.toUTF8.data.toList.map UInt8.toNat) src partialEdit
        ⟨candidate,some (← bytes extra)⟩ sites)
    let promoted := i.fields.foldl (fun bs f => bs.set f.first c.tags.2) src
    require s!"{ex.name}: altered original still decodes, old selection refused"
      (i.fields.length == c.roles.length && (V31.decode promoted).isSome &&
        !Safety.validate promoted candidate sites)
  IO.println s!"Checked linked {ex.name}: {guards}, visits {paths.map (·.visits)}"

private def refused (blood name : String) : IO Unit := do
  let args := #["goals","Checks/safety.blood",s!"demo.{name}","--safety","--json"]
  let out ← IO.Process.output {cmd := blood,args}
  let report ← IO.ofExcept (Lean.Json.parse out.stdout)
  let verdict ← IO.ofExcept (report.getObjValAs? String "verdict")
  let review ← IO.ofExcept (report.getObjVal? "safety")
  let left ← IO.ofExcept (review.getObjValAs? (List Lean.Json) "remaining")
  require s!"{name}: expected an open division" (out.exitCode == 2 && verdict == "UNKNOWN" &&
    left.length == 1 && left.all fun row => (row.getObjValAs? String "operation").toOption == some "IntDivChecked")
  IO.println s!"Refused linked {name}: division remains checked"

def tests (r : Runner) : IO Unit := do
  require "scalar loop: two concrete visits and an inductive cut"
    (Safety.check (loop false) targets plan && visit 12 == visit 24 && visit 24 == some ⟨0,2,5⟩)
  require "scalar loop: stale difference and missing backedge"
    (!Safety.check (loop true) targets plan &&
     !Safety.check (loop false) targets {plan with heads := cuts 254})
  let some (lean,blood) := r.executables | return
  let samples : List Sample :=
    [⟨"fold_words",false,["arithmetic","arithmetic"],[⟨[.word 0],32,[16,16]⟩],[]⟩,
     ⟨"fold_array",false,["arithmetic","store","load"],[⟨[.word 19],0,[16,16,16]⟩],["repeat"]⟩,
     ⟨"fold_slice",true,["load","arithmetic"],[⟨[.slice 64 [1,2,4]],7,[3,3]⟩],["length"]⟩,
     ⟨"fold_view",false,["load"],[⟨[.slice 8 [1,2,4]],7,[3]⟩],["length"]⟩,
     ⟨"fold_vec",true,["set","get","arithmetic"],[⟨[.word 3],7,[3,3,3]⟩],["filled","bufLen"]⟩,
     ⟨"resize_vec",false,["pop","get"],[⟨[.word 3],26,[1,1]⟩],["filled","push","truncate"]⟩,
     ⟨"from_array32",false,[],[⟨[],0x40600000,[]⟩],["array","from_array","reduce_add"]⟩,
     ⟨"from_array64",false,[],[⟨[],0x400c000000000000,[]⟩],["array","from_array","reduce_add"]⟩,
     ⟨"quiet32",false,["arithmetic"],[⟨[],0,[1]⟩],["array","from_array","reduce_add","bitcast"]⟩,
     ⟨"quiet64",false,["arithmetic"],[⟨[],0,[1]⟩],["array","from_array","reduce_add","bitcast"]⟩,
     ⟨"helper",true,["arithmetic"],[⟨[.word 255],128,[1]⟩],["call"]⟩,
     ⟨"products",true,["arithmetic"],[⟨[.word 18],1,[1]⟩],["record","update","tuple","extract"]⟩,
     ⟨"active",true,["arithmetic","arithmetic"],[],["tag","switch"]⟩,
     ⟨"admitted",true,["arithmetic"],[⟨[.word 4],4,[1]⟩],[]⟩,
     ⟨"casts",false,[],[⟨[.word 253],253,[]⟩],["fromInt","convert","toInt"]⟩,
     ⟨"float_vec",true,["set","get","arithmetic"],[⟨[.word 3],0x4000000000000000,[3,3,3]⟩],["filled","bufLen","bitcast","drop"]⟩]
  for ex in samples do linked r.dir lean blood ex
  for name in ["seam32","seam64","open_result"] do refused blood name

end Checks.SafetyPlans
