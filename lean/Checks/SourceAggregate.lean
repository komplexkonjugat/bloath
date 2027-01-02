import Checks.Support
import Checks.Translator
import Oath.BIR.Pin
import Oath.Source
import Lean.Data.Json

namespace Checks.Source.AggregateTests
open Oath.Source.Aggregate
open Oath.Source (Selection bytes)
open Oath.BIR.Generic (Action Code Config Datum Site dispatch fetch point)
open Oath.BIR.Generic.V31 (Module decodeModule)
set_option backward.match.sparseCases false

inductive Result where
  | word (n : Nat)
  | trap (fn kind : Nat) (origin : Option Nat)
  deriving DecidableEq, Repr

structure Trial where
  args : List Datum
  expect : Result
  drops : List Nat := []

private def casesFor (name : String) : List Trial :=
  let word := Datum.word
  let pair := fun a b => [word a,word b]
  let fault := fun k o => Result.trap 0 k (some o)
  let search := fun k => [Datum.slice 32 [2,5,5,19,100],word k]
  let bytesAt := fun i => [Datum.slice 8 [12,248,63],word i]
  let fixed := fun i => [Datum.slice 8 [1,2,3,4,5,6,7,8],word i]
  let color := fun tag => Datum.variant 1 tag []
  match name with
  | "fields" => [⟨pair 8 15,.word 8,[]⟩,⟨pair 172 256,.word 263,[]⟩]
  | "select" => [⟨[.variant 1 0 []],.word 0,[]⟩,⟨[.variant 1 1 [word 43]],.word 43,[]⟩,
      ⟨[.variant 1 2 (pair 15 3)],.word 12,[]⟩,⟨[.variant 1 9 []],.trap 0 8 none,[]⟩]
  | "tagged" => [⟨[word 91],.word 91,[]⟩]
  | "present" => [⟨[.variant 1 0 []],.word 1,[]⟩,⟨[.variant 1 1 [word 3]],.word 0,[]⟩]
  | "mark" => [⟨pair 127 128,.word 128,[]⟩,⟨pair 64 37,.word 37,[]⟩]
  | "ordered" => [⟨pair 1 3,.word 3,[]⟩,⟨pair 0 0,fault 1 13,[]⟩,⟨pair 4 0,fault 3 10,[]⟩]
  | "write" => [⟨pair 0 767,.word 767,[]⟩,⟨pair 7 12,.word 0,[]⟩,⟨pair 8 12,fault 3 4,[]⟩]
  | "fixed" => [⟨fixed 7,.word 8,[]⟩,⟨fixed 8,fault 3 0,[]⟩]
  | "get" | "call" | "view_byte" =>
    [⟨bytesAt 1,.word 248,[]⟩,⟨bytesAt 3,.word 0,[]⟩,⟨[.slice 8 [],word 0],.word 0,[]⟩]
  | "binary_search" => [⟨[.slice 32 [],word 1],.word 0,[]⟩,⟨search 1,.word 0,[]⟩,
      ⟨search 5,.word 1,[]⟩,⟨search 17,.word 3,[]⟩,⟨search 101,.word 5,[]⟩]
  | "view_word" => [⟨[.slice 32 [90000,1],word 0],.word 90000,[]⟩,
      ⟨[.slice 32 [90000,1],word 2],fault 3 0,[]⟩]
  | "byte" => [⟨[word 1],.word 195,[1]⟩,⟨[word 2],.word 168,[1]⟩,⟨[word 6],.word 0,[1]⟩]
  | "equal" => [⟨[.text (bytes "blue")],.word 1,[]⟩,⟨[.text (bytes "bleu")],.word 0,[]⟩]
  | "buffers" => [⟨pair 0 78,.word 78,[3,2]⟩,⟨pair 1 81,.word 81,[2,3]⟩]
  | "cleanup" => [⟨pair 1 2,.word 5,[2]⟩,⟨pair 2 0,fault 1 8,[2]⟩,⟨pair 3 0,fault 3 5,[]⟩]
  | "vec_u32_safe" => [⟨[word 65536],.word 65543,[1]⟩,⟨[word 255],.word 248,[1]⟩]
  | "vec_write_self" => [⟨[word 1],.word 5,[1]⟩,⟨[word 244],.word 244,[1]⟩]
  | "nested_struct" => [⟨pair 17 51,.word 43,[]⟩,⟨pair 7 7,.word 9,[]⟩]
  | "enum_param_and_local_is" => [⟨[color 0],.word 1,[]⟩,⟨[color 2],.word 0,[]⟩]
  | "enum_is_twice" => [⟨[color 0],.word 11,[]⟩,⟨[color 1],.word 22,[]⟩,⟨[color 2],.word 33,[]⟩]
  | "enum_two_is" => [⟨[color 2,color 0],.word 9,[]⟩,⟨[color 1,color 0],.word 7,[]⟩,
      ⟨[color 0,color 2],.word 5,[]⟩]
  | "view_fixed" => [⟨fixed 7,.word 8,[]⟩,⟨fixed 8,.word 0,[]⟩]
  | "mini_sieve" => [⟨pair 0 4,.word 0,[]⟩,⟨pair 5 4,.word 1,[]⟩,⟨pair 8 6,.word 1,[]⟩,
      ⟨pair 8 7,.word 0,[]⟩]
  | _ => []

-- Keep a trace of completed drops. In particular a trapping read
-- cannot run the destructor on the successful successor.
private def sourceRun (mode : Oath.BIR.Mode) : Nat → State → List Nat → Option (Result × List Nat)
  | 0,_,_ => none
  | _+1,.stop (.returned (.word v)),ds => some (.word v,ds.reverse)
  | _+1,.stop (.trap f k o),ds => some (.trap f k o,ds.reverse)
  | n+1,s@(.run _ _ _ _ t),ds => do
    let ds := match t with | .drop i .. => i::ds | _ => ds
    sourceRun mode n (← step mode s) ds
  | _,_,_ => none

private def targetRun (p : Code) : Nat → Config → List Nat → Option (Result × List Nat)
  | 0,_,_ => none
  | _+1,(.stop st (.returned (.word v)),_),ds => do
    guard st.saved.isEmpty
    return (.word v,ds.reverse)
  | _+1,(.stop st (.trap k o none),_),ds => do
    guard ((← fetch p (point st)).origin == o)
    return (.trap st.id k o,ds.reverse)
  | n+1,(.run st,w),ds => do
    let a := (← fetch p (point st)).action
    let .tick c m := dispatch p (.run st,w) | none
    let ds := match a with | .drop j => j::ds | _ => ds
    targetRun p n (c,{w with memory := m}) ds
  | _,_,_ => none

private def inputs (xs : List Datum) : Inputs := fun i => xs[i]?.getD (.other [])

private def compareRuns (name : String) (m : Module) (q : Context)
    (arity : Nat) (t : Flow) : IO Unit := do
  let trials := casesFor name
  require name (!trials.isEmpty)
  for (a,i) in trials.zipIdx do
    let x := inputs a.args
    let some ds := a.drops.mapM (q.locals m.entry) | throw (IO.userError "missing owner")
    for mode in [Oath.BIR.Mode.contract,.frozen] do
      let tag := s!"{name} #{i} {repr mode}"
      let src := sourceRun mode 512 (.run m.entry x [] [] t) []
      let bir := targetRun q.code 2048 (entry m.entry arity x {memory := .empty,mode}) []
      require s!"{tag} source {repr src}" (a.args.length == arity && src == some (a.expect,a.drops))
      require s!"{tag} BIR {repr bir}" (bir == some (a.expect,ds))

private def edit (q : Context) (b pc : Nat) (a : Action) : Context :=
  {q with code := q.code.map fun (k,i) => (k,if k == ⟨0,b,pc⟩ then {i with action := a} else i)}

-- Mutate both places in a LoadPlace row, so the two encodings still
-- agree. First require a real v33 decode and the intended change.
private def changed (s : Selection) (wire : List Nat) (site : Site)
    (changes : List (Nat × Nat)) (want : Action) : IO Unit := do
  let bad := changes.foldl (fun w (i,b) => w.set i b) wire
  let some m := decodeModule bad | throw (IO.userError "mutated link failed to decode")
  require s!"mutated row {site.block}.{site.pc}" ((fetch m.image.code site).any (·.action == want))
  require "refuse mutated v33 link" (!checkSourceModule s m)

private def mutations (name : String) (s : Selection) (wire : List Nat) (m : Module)
    (q : Context) (arity : Nat) (t : Flow) : IO Unit := do
  let bad := fun label q' => require s!"{name}: {label}" (!validates q' m.entry arity t)
  let change := fun b pc => changed s wire ⟨0,b,pc⟩
  match name with
  | "fields" =>
    change 0 8 [(498,2),(507,2)] (.extract 6 (.slot 2) [(.record 1,2)])
    bad "other tuple field" (edit q 0 12 (.extract 9 (.slot 3) [(.tuple,1)]))
    bad "other store field" (edit q 0 6 (.update 2 4 [(.record 1,2)] false))
    let some r := elaborateSource s | throw (IO.userError "missing types")
    let some c := r.program.types[2]? | throw (IO.userError "missing record")
    require "source indexed offsets" (c.plan.fields.map (·.offset) == [8,0,4])
    let plan := {c.plan with fields := c.plan.fields.reverse}
    require "changed source offsets" (layouts s.target (r.program.types.set 2 {c with plan}) m).isNone
    let structs := m.structs.map fun d => {d with fields := {d.fields with
      items := d.fields.items.map fun f => {f with alignment := 16}}}
    require "changed BIR field alignment" (!checkSourceModule s {m with structs})
  | "select" =>
    change 0 4 [(570,3)] (.switch 12 [(0,4),(1,5),(3,6)] 8)
    let some {action := .variantRead d id p k _ data,..} := fetch q.code ⟨0,6,2⟩
      | throw (IO.userError "missing payload")
    bad "wrong payload" (edit q 6 2 (.variantRead d id p k 0 data))
    bad "wrong enum declaration" (edit q 0 3 (.enumTag 12 8 2 5))
    bad "wrong fallback" (edit q 8 0 (.trap 3))
  | "tagged" => bad "constructed wrong tag" (edit q 0 1 (.make 1 (.variant 1 0) [0]))
  | "present" => bad "reversed is" (edit q 0 4 (.switch 6 [(0,4)] 3))
  | "mark" =>
    bad "different read index" (edit q 1 8 (.guard (.load 8 2 3 ⟨8,.owned 64⟩) .proved))
    bad "different write index" (edit q 1 11 (.guard (.store 2 3 10 ⟨8,.owned 64⟩) .proved))
    bad "wrong fill" (edit q 1 0 (.fill 2 63 0 8))
    bad "nonzero initialization" (edit q 0 0 (.literal 0 1))
  | "ordered" =>
    change 1 7 [(490,1),(500,1)] (.guard (.load 7 2 6 ⟨8,.owned 4⟩) .proved)
    -- Move division by d ahead of the checked read. Use the already
    -- materialized 9 as numerator to make both faults executable.
    let some div := fetch q.code ⟨0,1,11⟩ | throw (IO.userError "missing division")
    let some arg := fetch q.code ⟨0,1,10⟩ | throw (IO.userError "missing divisor")
    let p := q.code.map fun (k,i) =>
      (k,if k == ⟨0,1,6⟩ then arg else if k == ⟨0,1,7⟩ then
        {div with action := .guard (.arithmetic 10 ⟨8,false⟩ .div 4 9) .checked}
      else if k.block == 1 && 8 ≤ k.pc && k.pc ≤ 11 then
        (fetch q.code {k with pc := k.pc-2}).getD i else i)
    bad "division before bounds" {q with code := p}
    for mode in [Oath.BIR.Mode.contract,.frozen] do
      let j := entry m.entry arity (inputs [.word 4,.word 0]) {memory := .empty,mode}
      require "different first fault" (targetRun p 64 j [] == some (.trap 0 1 (some 13),[]))
  | "write" => change 1 4 [(421,1)] (.guard (.store 2 4 3 ⟨32,.owned 8⟩) .proved)
  | "fixed" => bad "wrong extent" (edit q 0 1 (.guard (.load 1 0 0 ⟨8,.slice (some 9)⟩) .checked))
  | "call" =>
    let some {action := .direct d w g [a,b] data,..} := fetch q.code ⟨0,0,1⟩
      | throw (IO.userError "missing slice call")
    bad "wrong argument slot" (edit q 0 1 (.direct d w g [{a with src := .slot 1},b] data))
    bad "wrong element width" (edit q 0 1 (.direct d w g [{a with type := .slice 32 none},b] data))
  | "get" | "view_byte" => bad "reversed length guard" (edit q 0 (if name == "get" then 3 else 5) (.branch 3 3 2))
  | "view_word" => change 0 3 [(294,1),(307,1)] (.guard (.load 2 2 1 ⟨32,.slice none⟩) .proved)
  | "binary_search" =>
    bad "read at lo" (edit q 3 11 (.guard (.load 16 0 6 ⟨32,.slice none⟩) .checked))
    bad "wrong back edge" (edit q 8 1 (.jump 2))
  | "buffers" =>
    let (owner,slot) ← bufferDropOffsets wire m
    change 2 0 [(owner,2),(slot,2)] (.drop 2)
    bad "early return omits cleanup" (edit q 2 4 (.ret 13))
    bad "early drop of accessed owner" (edit q 2 0 (.drop 2))
    bad "normal path drops other owner" (edit q 4 6 (.drop 3))
    bad "normal path returns before drop" (edit q 4 12 (.ret 24))
    bad "wrong buffer address" (edit q 4 7 (.guard (.bufSet 2 16 20 8) .proved))
    bad "wrong loan" (edit q 4 3 (.bufField 18 2 (.word 8) false))
    let frames := m.frames.map fun a => if a.fn.id != m.entry then a else
      {a with effects := a.effects.map fun e => {e with regs := e.regs.set 7 ⟨2,some 2⟩}}
    require "borrowed register loan mismatch" (!checkSourceModule s {m with frames})
  | "cleanup" =>
    bad "drop before trapping access" (edit q 0 7 (.drop 2))
    bad "skip drop on arithmetic trap" (edit q 0 8 (.literal 7 0))
  | "byte" =>
    bad "string bytes" (edit q 0 0 (.strConst 0 (bytes "cedre")))
    bad "string early return" (edit q 2 3 (.ret 7))
    bad "string false edge" (edit q 3 0 (.jump 1))
    let frames := m.frames.map fun a => if a.fn.id != m.entry then a else
      {a with effects := a.effects.map fun e => {e with regs := e.regs.set 0 ⟨1,none⟩}}
    require "owned instead of static" (!checkSourceModule s {m with frames})
  | "equal" => bad "wrong string operand" (edit q 0 2 (.strEq 2 0 0))
  | "vec_u32_safe" => bad "changed computed value" (edit q 0 6 (.literal 5 6))
  | "vec_write_self" =>
    let some borrow := fetch q.code ⟨0,0,10⟩ | throw (IO.userError "missing store loan")
    let p := q.code.map fun (k,i) =>
      (k,if k == ⟨0,0,7⟩ then borrow else if k.definition == 0 && k.block == 0 && 8 ≤ k.pc && k.pc ≤ 10 then
        (fetch q.code {k with pc := k.pc-1}).getD i else i)
    bad "destination borrowed before self-read" {q with code := p}
  | "nested_struct" =>
    bad "other inner field" (edit q 0 7 (.extract 6 (.slot 2) [(.record 2,1),(.record 1,1)]))
  | "enum_param_and_local_is" => bad "local is tests wrong tag" (edit q 2 4 (.switch 14 [(0,7)] 8))
  | "enum_is_twice" =>
    let frames := m.frames.map fun a =>
      let slots := a.fn.slots.map fun v => if v.id == 2 then {v with ownership := ⟨1,some 1⟩} else v
      {a with fn := {a.fn with slots},effects := a.effects.map fun e => {e with slots := e.slots.set 2 ⟨1,some 1⟩}}
    require "discriminant loan reused for second test" (!checkSourceModule s {m with frames})
  | "enum_two_is" => bad "test first parameter twice" (edit q 5 1 (.copy (.reg 5) (.slot 0) false))
  | "view_fixed" => bad "wrong folded extent" (edit q 0 0 (.literal 0 9))
  | "mini_sieve" =>
    change 7 16 [(1168,1)] (.jump 1)
    bad "wrong outer back edge" (edit q 9 6 (.jump 5))
    bad "increment by two" (edit q 9 1 (.literal 28 2))
  | _ => throw (IO.userError "unknown source fixture")

private def compressed (name : String) : Bool :=
  ["byte","equal","buffers","cleanup","vec_u32_safe","vec_write_self"].contains name

private def verify (s : Selection) (name : String) (data : ByteArray) (negative : Bool) : IO Unit := do
  let wire := data.data.toList.map UInt8.toNat
  let some m := decodeModule wire | throw (IO.userError "aggregate link")
  require s!"aggregate source lowering: {name}" (checkSourceModule s m)
  -- Exercise the wire entry point directly on the small fixtures. Reuse
  -- the decoded module for the large links that include the whole stdlib.
  unless compressed name do
    require s!"aggregate wire check: {name}" (check s wire)
  let some r := elaborateSource s | throw (IO.userError "aggregate typing")
  let some ls := tables s r.program m | throw (IO.userError "aggregate tables")
  let some db := source s r.program ls.layouts.names | throw (IO.userError "aggregate source")
  let some f := db.lookup s.entry | throw (IO.userError "aggregate entry")
  let q := ls.context m
  let t := startFlow db ls.callees f
  compareRuns name m q f.params t
  if negative then mutations name s wire m q f.params t

private def frozen (ns name : String) : IO ByteArray := do
  if compressed name then
    let p ← IO.Process.spawn {
      cmd := "gzip",args := #["-dc",s!"Checks/source/{ns}/{name}.bir.gz"],stdout := .piped}
    let data ← p.stdout.readBinToEnd
    require name ((← p.wait) == 0)
    return data
  unhex (← IO.FS.readFile s!"Checks/source/{ns}/{name}-bir.hex").trimAscii.toString

-- refute emits a report entry, while the safety link has a library
-- entry. Compare the decoded code and the evaluator's concrete fault.
private def orderedFault (bin file : String) (out : System.FilePath) (data : ByteArray) : IO Unit := do
  let marked := out.toString ++ ".blood"
  writeMarked marked (← IO.FS.readFile file) "ordered"
  let res ← IO.Process.output {cmd := bin,args := #["refute",marked,"memory.ordered","--json",
    "--emit-bir","--out",out.toString ++ ".ocv"]}
  require "ordered: live evaluator" (res.exitCode == 1)
  let report ← IO.ofExcept (Lean.Json.parse res.stdout)
  let c ← IO.ofExcept (report.getObjVal? "counterexample")
  let args ← IO.ofExcept (c.getObjValAs? (List Lean.Json) "input")
  let xs ← IO.ofExcept (args.mapM (·.getObjValAs? Nat "value"))
  let trap ← IO.ofExcept (c.getObjValAs? String "trap")
  let loc ← IO.ofExcept (c.getObjVal? "at")
  let fn ← IO.ofExcept (loc.getObjValAs? String "function")
  let expr ← IO.ofExcept (loc.getObjValAs? String "expression")
  let live ← IO.FS.readBinFile (out.toString ++ ".bir")
  let some m := decodeModule (live.data.toList.map UInt8.toNat) | throw (IO.userError "ordered report")
  let some n := decodeModule (data.data.toList.map UInt8.toNat) | throw (IO.userError "ordered library")
  require "ordered: live instructions" (m.entry == n.entry && m.image.code == n.image.code)
  require "ordered: evaluator fault" (xs == [0,0] && trap == "division_by_zero" &&
    fn == "memory.ordered" && expr == "n / d")

-- Keep the full safety links, including unselected standard-library
-- frames. Request the original bytes on the supported plan
-- exports. For other entries, goals without --plan-out still emits
-- the digest of the complete link, even for an incomplete review.
private def runCases (ns : String) (names : List String) (expectedPlans : Nat) : IO Unit :=
    IO.FS.withTempDir fun dir => do
  let path : System.FilePath := "../build/bin/bloath"
  let cmd ← match ← IO.getEnv "OATH_BLOOD" with
    | some bin => pure (some bin)
    | none => pure (if ← path.pathExists then some path.toString else none)
  let file := s!"Checks/source/{ns}.blood"
  let bs := (← IO.FS.readBinFile file).data.toList.map UInt8.toNat
  let mut plans := 0
  for name in names do
    let s : Selection := ⟨.linux64,⟨[],[bytes ns,bytes name]⟩,[],[("input.blood",bs)]⟩
    let data ← frozen ns name
    verify s name data true
    if let some bin := cmd then
      let out := dir / name
      let plan := ["fields","present","get","view_byte","buffers"].contains name ||
        (ns == "aggregate" && name != "mini_sieve")
      let args := #["goals",file,ns ++ "." ++ name,"--safety","--json"]
      let result ← IO.Process.output {cmd := bin,args := if plan then args ++ #["--plan-out",out.toString] else args}
      let report ← IO.ofExcept (Lean.Json.parse result.stdout)
      let subject ← IO.ofExcept (report.getObjValAs? String "subject")
      let verdict ← IO.ofExcept (report.getObjValAs? String "verdict")
      require s!"{name}: {result.stderr}" ((result.exitCode == 0 && verdict == "PROVED") ||
        (!plan && result.exitCode == 2 && verdict == "UNKNOWN"))
      require s!"{name}: live subject" (subject == Oath.BIR.Pin.hex (Oath.sha256 data))
      if name == "ordered" then orderedFault bin file out data
      if plan then
        let live ← IO.FS.readBinFile (out / "original.bir")
        require s!"{name}: live bytes" (live == data)
        verify s name live false
        plans := plans+1
  if cmd.isSome then require s!"live {ns} plans" (plans == expectedPlans)
  IO.println s!"Checked {names.length} {ns} lowerings in both modes, live subjects: {cmd.isSome}, plans: {plans}"

def testsMemory : IO Unit :=
  runCases "memory" ["fields","select","tagged","present","mark","ordered","write","fixed","get",
    "call","view_byte","view_word","binary_search","byte","equal","buffers","cleanup"] 5

def testsAggregate : IO Unit :=
  runCases "aggregate" ["vec_u32_safe","vec_write_self","nested_struct","enum_param_and_local_is",
    "enum_is_twice","enum_two_is","view_fixed","mini_sieve"] 7

def tests : IO Unit := do
  testsMemory
  testsAggregate

end Checks.Source.AggregateTests
