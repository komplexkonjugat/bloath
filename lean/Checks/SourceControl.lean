import Checks.Support
import Checks.Translator
import Oath.Source
import Lean.Data.Json

namespace Checks.Source.ControlTests
open Oath.Source.Control
open Oath.Source (Selection Symbol bytes)
open Oath.BIR.Generic (Action Code Config Instruction Site fetch point dispatch)
set_option backward.match.sparseCases false

private def moduleFor (name : String) := if name == "choose" then "scalar" else "control"
private def symbol (name : String) : Symbol := ⟨[],[bytes (moduleFor name),bytes name]⟩

private def joins := ["bounded","seqWhile","seqFor","nestedFor","forWhile","forCondition"]

private def sourceRun (db : Program) (mode : Oath.BIR.Mode) : Nat → State → Option State
  | 0,s => some s
  | _+1,.stop o => some (.stop o)
  | k+1,s => (step db mode s).bind (sourceRun db mode k)

-- Use dispatch independently of the validator. A request, a proof gap
-- or a missing instruction cannot count as a successful comparison.
private def targetRun (p : Code) : Nat → Config → Option Config
  | 0,j => some j
  | _+1,(.stop s e,w) => some (.stop s e,w)
  | k+1,(.run st,w) =>
    match (dispatch p (.run st,w) : Oath.BIR.Generic.Packets.Op (.run st)) with
    | .tick c m => targetRun p k (c,{w with memory := m})
    | _ => none

private def identify (q : Context) (id : Nat) : Option Symbol :=
  (q.layouts.find? fun (_,l) => l.layout.entry == id).map Prod.fst

private def observation (q : Context) : Config → Option Outcome
  | (.stop _ (.returned (.word v)),_) => some (.returned v)
  | (.stop st .denied,_) => do return .denied (← (← fetch q.code (point st)).origin)
  | (.stop st (.trap k (some site) caller),_) => do
    let origin ← (← fetch q.code (point st)).origin
    let fn ← identify q st.id
    match caller with
    | none => guard (origin == site); return .trap k fn origin
    | some id =>
      let c::_ := st.saved | none
      let call ← fetch q.code ⟨c.id,c.frame.block,c.frame.pc⟩
      guard (k == 4 && id == c.id && call.origin == some site)
      return .trap k fn origin (some (← identify q id,site))
  | _ => none

private def casesFor (name : String) : List (List Nat × Outcome) :=
  let fault := fun k o => Outcome.trap k (symbol name) o
  let pre := fun o => Outcome.trap 4 (symbol "diff") 0 (some (symbol name,o))
  match name with
  | "early" => [([0],fault 5 0),([1],fault 5 3),([2],.returned 3),([255],fault 0 12)]
  | "caller" => [([0,2],pre 5),([8,3],.returned 14),([99,0],.trap 5 (symbol "diff") 3),
      ([255,255],fault 0 1),([200,120],fault 0 8)]
  | "orderedArgs" => [([255,0],fault 0 1),([0,0],fault 1 4),([1,1],pre 0),([9,2],.returned 5)]
  | "fib" => [([0],.returned 0),([7],.returned 13),([13],.returned 233),([14],fault 0 8)]
  | "fact" => [([0],.returned 1),([5],.returned 120),([6],fault 0 8)]
  | "gcd" => [([0],fault 5 0),([0xc9],.returned 3),([0xed],.returned 1),([0x0f],.returned 15)]
  | "sum" => [([0],.returned 0),([5],.returned 10),([30],fault 0 8)]
  | "inclusive" => [([0],.returned 0),([5],.returned 15),([30],fault 0 9)]
  | "nested" => [([0,2],.returned 1),([3,3],.returned 11),([3,1],.returned 9),
      ([12,255],fault 0 39),([25,0],fault 0 48)]
  | "exit" => [([0,0],fault 5 0),([4,3],.returned 3),([4,4],fault 5 0),([4,6],fault 5 0)]
  | "condition" => [([0],fault 5 0),([10],.returned 5)]
  | "innerCondition" => [([0],fault 5 0),([3],.returned 18)]
  | "choose" => [([1,16,1],fault 2 11),([2,1,0],.returned 3),([0,16,1],.returned 1),([3,1,1],.returned 6)]
  | "bounded" => [([0,0],fault 5 0),([4,2],.returned 2),([2,5],.returned 2)]
  | "seqWhile" => [([0,0],fault 5 0),([2,3],.returned 5),([0,4],.returned 4)]
  | "seqFor" => [([0,0],fault 5 0),([3,4],.returned 9),([0,3],.returned 3)]
  | "nestedFor" => [([0,0],fault 5 0),([3,2],.returned 9),([2,0],fault 5 0)]
  | "forWhile" => [([0,0],fault 5 0),([3,2],.returned 4),([4,2],.returned 7)]
  | "forCondition" => [([0,0],fault 5 0),([3,3],.returned 7),([3,1],.returned 6)]
  | "spin" => [([0],fault 1 11)]
  | _ => []

private def compareRuns (q : Context) (fn : Symbol) (id : Nat) (f : Function)
    (xs : List Nat) (mode : Oath.BIR.Mode) (want : Outcome) : Bool := Id.run do
  if xs.length != f.params.length then return false
  let x := fun i => xs[i]?.getD 0
  let some (.stop o) := sourceRun q.db mode 20000 (.run fn x [] [] f.body) | return false
  let some j := targetRun q.code 40000 (entry id f x {memory := .empty,mode}) | return false
  return o == want && observation q j == some want

private def edit (q : Context) (site : Site) (change : Instruction → Instruction) : Context :=
  {q with code := q.code.map fun (k,i) => (k,if k == site then change i else i)}

-- Change one jump or false destination in the linked bytes. Check the
-- decoded instruction and, for runnable edits, the changed return value.
private def reroute (q : Context) (s : Selection) (wire : List Nat) (block pc old dst : Nat)
    (run : Option (List Nat × Nat)) : IO Unit := do
  let site : Site := ⟨0,block,pc⟩
  let label := s!"{block}.{pc}: {old} to {dst}"
  let some i := fetch q.code site | throw (IO.userError s!"missing edge {label}")
  let (offset,action) ← match i.action with
    | .jump j => do
      require label (j == old)
      pure (1,Action.jump dst)
    | .branch c y n => do
      require label (n == old)
      pure (3,Action.branch c y dst)
    | _ => throw (IO.userError s!"expected edge {label}")
  let changed := wire.set (i.first+offset) dst
  let some m := Oath.BIR.Generic.V31.decodeModule changed | throw (IO.userError s!"edited link {label}")
  let p := m.image.code
  require s!"refuse {label}" ((fetch p site).any (·.action == action) && !check s changed)
  if let some (xs,wrong) := run then
    let some f := q.db.lookup s.entry | throw (IO.userError "missing entry")
    let start := entry m.entry f (fun i => xs[i]?.getD 0) {memory := .empty,mode := .contract}
    require s!"edited result {label}"
      ((targetRun p 512 start).bind (observation {q with code := p}) == some (.returned wrong))

private def mutations (name : String) (q : Context) (s : Selection) (wire : List Nat) : IO Unit := do
  let bad := fun label q' => require s!"{name}: {label}" (!validates q')
  let atSite := fun b pc a => edit q ⟨0,b,pc⟩ fun i => {i with action := a}
  let move := reroute q s wire
  match name with
  | "caller" =>
    let some {action := .direct dst w g [a,b] data,..} := fetch q.code ⟨0,0,6⟩
      | throw (IO.userError "missing linked call")
    let some helper := q.db.lookup (symbol "diff") | throw (IO.userError "missing helper")
    require "entry requires in contract mode" (compareRuns q (symbol "diff") g helper [0,2] .contract (.denied 0))
    require "entry requires in frozen mode"
      (compareRuns q (symbol "diff") g helper [0,2] .frozen (.trap 4 (symbol "diff") 0))
    let call := fun id args => atSite 0 6 (.direct dst w id args data)
    bad "dropped argument" (call g [a])
    bad "swapped actuals" (call g [{a with src := b.src},{b with src := a.src}])
    bad "wrong callee" (call 0 [a,b])
    bad "wrong call origin" (edit q ⟨0,0,6⟩ fun i => {i with origin := some 4})
    bad "wrong clause origin" (edit q ⟨1,4,0⟩ fun i => {i with origin := some 3})
    bad "skipped continuation" (atSite 0 7 (.ret dst))
    bad "lost caller local" (atSite 0 9 (.copy (.reg 7) (.slot 2) false))
  | "early" =>
    bad "early return skips both ensures" (atSite 2 2 (.ret 3))
    bad "skipped second ensures" (atSite 6 4 (.jump 7))
    bad "changed second trap" (atSite 9 0 (.trap 4))
  | "fib" =>
    bad "skipped recursive continuation" (atSite 4 5 (.ret 9))
    bad "reused first result" (atSite 4 9 (.guard (.arithmetic 14 ⟨8,false⟩ .add 9 9) .checked))
  | "nested" =>
    bad "break exits outer loop" (atSite 10 2 (.jump 14))
    bad "continue targets outer header" (atSite 12 6 (.jump 1))
    bad "altered outer exit" (atSite 1 3 (.branch 4 4 3))
    bad "wrong inner back edge" (atSite 12 6 (.jump 7))
    bad "lost loop state" (atSite 13 4 (.copy (.slot 3) (.reg 30) false))
  | "exit" =>
    bad "continue instead of break" (atSite 10 2 (.jump 1))
    bad "skipped return" (atSite 12 3 (.jump 1))
  | "condition" => bad "condition break restarts loop" (atSite 4 2 (.jump 1))
  | "innerCondition" =>
    move 8 2 18 2 (some ([3],7))
    move 12 10 5 1 (some ([3],4))
  | "choose" => move 0 3 3 2 (some ([2,1,0],4))
  | "bounded" =>
    move 1 3 4 3 (some ([2,5],5))
    move 3 3 6 5 (some ([4,2],4))
  | "seqWhile" =>
    move 2 2 5 6 none
    move 8 5 6 7 (some ([2,3],3))
  | "seqFor" =>
    move 3 2 6 7 none
    move 6 7 7 9 (some ([3,4],3))
  | "nestedFor" =>
    move 2 8 5 6 none
    move 9 2 6 4 (some ([3,2],3))
    bad "lost outer successor" (atSite 2 3 (.copy (.slot 6) (.reg 8) false))
  | "forWhile" =>
    move 2 8 5 6 none
    move 8 3 11 10 (some ([3,2],9))
    move 10 10 6 4 (some ([3,2],2))
  | "forCondition" =>
    move 11 2 26 4 (some ([3,3],2))
    move 23 1 25 24 (some ([3,1],7))
  | "sum" =>
    bad "missing increment" (atSite 4 1 (.copy (.slot 4) (.reg 8) false))
    bad "changed range back edge" (atSite 4 2 (.jump 3))
  | "inclusive" => bad "increment at upper bound" (atSite 4 3 (.branch 9 6 5))
  | "spin" => bad "divergence to exit" (atSite 3 0 (.jump 2))
  | "orderedArgs" =>
    let order := [3,4,5,0,1,2,6,7]
    let swapped ← q.code.mapM fun (k,i) => do
      if k.definition != 0 then return (k,i)
      let some row := fetch q.code {k with pc := order[k.pc]?.getD k.pc}
        | throw (IO.userError "argument pc")
      return (k,row)
    bad "second fault before first" {q with code := swapped}
    let some f := q.db.lookup (symbol name) | throw (IO.userError "missing caller")
    let start := entry 0 f (fun i => if i == 0 then 255 else 0) {memory := .empty,mode := .contract}
    require "reordering changes the first fault"
      ((targetRun swapped 16 start).bind (observation {q with code := swapped}) ==
        some (.trap 1 (symbol name) 4))
  | "gcd" => bad "reversed base case" (atSite 0 11 (.branch 8 3 2))
  | "fact" => bad "weakened recursion guard" (atSite 0 0 (.literal 0 0))
  | _ => throw (IO.userError "unexpected control fixture")

-- The evaluator confirms the concrete point before emitting a refutation.
-- Compare its clause, call site and trap with the same input in both machines.
private def witness (name : String) (q : Context) (id : Nat) (f : Function) (report : String) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse report)
  let c ← IO.ofExcept (json.getObjVal? "counterexample")
  let args ← IO.ofExcept (c.getObjValAs? (List Lean.Json) "input")
  let xs ← IO.ofExcept (args.mapM (·.getObjValAs? Nat "value"))
  let tag ← IO.ofExcept (c.getObjValAs? String "trap")
  let loc ← IO.ofExcept (c.getObjVal? "at")
  let fn ← IO.ofExcept (loc.getObjValAs? String "function")
  let req ← IO.ofExcept (c.getObjVal? "requires_at")
  let some (_,want) := (casesFor name).find? (·.1 == xs) | throw (IO.userError s!"new point {name} {xs}")
  let .trap k _ origin blame := want | throw (IO.userError "expected trap")
  let expr ← IO.ofExcept (loc.getObjValAs? String "expression")
  let expected := if joins.contains name then "r > 0" else match name with
    | "early" | "exit" | "gcd" | "condition" | "innerCondition" => "r > 0"
    | "choose" => "x << count"
    | "caller" => "diff(a, y)"
    | "orderedArgs" => "10 / y"
    | "fib" => "fib(n - 1) + fib(n - 2)"
    | "fact" => "n * fact(n - 1)"
    | "sum" => "acc += i"
    | "inclusive" => "a += i"
    | "nested" => if origin == 39 then "acc += j" else "acc += i"
    | "spin" => "1 / x"
    | _ => ""
  let tags := ["integer_overflow","division_by_zero","shift_out_of_bounds","bounds_check",
    "requires_violation","ensures_violation"]
  require s!"blood.eval {name} {xs} {tag} at {expr}" (fn == moduleFor name ++ "." ++ name && expr == expected && tags[k]? == some tag &&
    compareRuns q (symbol name) id f xs .contract want)
  if blame.isSome then
    let callee ← IO.ofExcept (req.getObjValAs? String "function")
    let clause ← IO.ofExcept (req.getObjValAs? String "expression")
    require "requires attribution" (callee == "control.diff" && clause == "x >= y")
  else require "unexpected requires attribution" (req == .null)

private def verify (s : Selection) (name : String) (wire : List Nat) (report : Option String) : IO Unit := do
  require s!"control {name}: selected lowering" (check s wire)
  let some db := source s | throw (IO.userError "control resolution")
  let some f := db.lookup s.entry | throw (IO.userError "control entry")
  let some m := Oath.BIR.Generic.V31.decodeModule wire | throw (IO.userError "control v33")
  let some ls := tables s db m | throw (IO.userError "control layouts")
  let q : Context := ⟨m.image.code,db,ls⟩
  for (xs,want) in casesFor name do
    for mode in [Oath.BIR.Mode.contract,.frozen] do
      require s!"{name} {xs} {repr mode}" (compareRuns q s.entry m.entry f xs mode want)
  if name == "spin" then
    let x := fun _ => 1
    let some (.run _ _ _ _ _) := sourceRun db .contract 256 (.run s.entry x [] [] f.body)
      | throw (IO.userError "source stopped spinning")
    let some (.run _,_) := targetRun q.code 512 (entry m.entry f x {memory := .empty,mode := .contract})
      | throw (IO.userError "BIR stopped spinning")
  mutations name q s wire
  if let some text := report then witness name q m.entry f text

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let bin : System.FilePath := "../build/bin/bloath"
  let cmd ← match ← IO.getEnv "OATH_BLOOD" with
    | some path => pure (some path)
    | none => pure (if ← bin.pathExists then some bin.toString else none)
  let examples := ["early","caller","orderedArgs","fib","fact","gcd","sum","inclusive","nested","exit","spin",
    "condition","innerCondition","choose"] ++ joins
  for name in examples do
    let file := if name == "choose" then "Checks/source/scalars.blood"
      else if joins.contains name then "Checks/source/loopJoins.blood"
      else if name == "condition" || name == "innerCondition" then "Checks/source/conditions.blood"
      else "Checks/source/control.blood"
    let b ← IO.FS.readBinFile file
    let s : Selection := ⟨.linux64,symbol name,[],[("input.blood",b.data.toList.map UInt8.toNat)]⟩
    verify s name (← faultBytes s!"source/{name}") none
    if let some tool := cmd then
      let out := (dir / name).toString
      -- Only the scalar fixture already opts in. Keep the sources embedded
      -- in Refusal and shared with stock Blood unchanged.
      let file ← if name != "choose" then do
          let marked := out ++ ".blood"
          writeMarked marked (← IO.FS.readFile file) name
          pure marked
        else pure file
      let result ← IO.Process.output {cmd := tool,args := #["refute",file,moduleFor name ++ "." ++ name,"--json",
        "--emit-bir","--out",out ++ ".ocv"]}
      require s!"control {name}: {result.stderr} {result.stdout}" (result.exitCode == 1)
      let data ← IO.FS.readBinFile (out ++ ".bir")
      verify s name (data.data.toList.map UInt8.toNat) (some result.stdout)
  IO.println s!"Checked {examples.length} control lowerings in both modes, live links: {cmd.isSome}"

end Checks.Source.ControlTests
