import Checks.Support
import Checks.Translator
import Oath.BIR.Pin
import Oath.Source
import Lean.Data.Json

namespace Checks.Source.ComposeTests
open Oath.Source (Selection bytes)
open Oath.Source.Compose
open Oath.BIR.Generic (Action Arithmetic Code Config Datum Site fetch)
open Oath.BIR.Generic.Batch (Request)
open Oath.BIR.Generic.V31 (Module decodeModule)
open Oath.Ground.GroundGate (Pair)
set_option backward.match.sparseCases false

private def file (path : String) : IO (List Nat) := do
  return (← IO.FS.readBinFile path).data.toList.map UInt8.toNat

private def direct (path ns name : String) : IO Selection := do
  return ⟨.linux64,⟨[],[bytes ns,bytes name]⟩,[],[("input.blood",← file path)]⟩

private def decode (name : String) (wire : List Nat) : IO Module := do
  let some m := decodeModule wire | throw (IO.userError s!"{name}: expected a linked v33 module")
  return m

-- Check the route being exercised as well as dispatch over the union.
private def validate (name : String) (s : Selection) (r : Route) (wire : List Nat) : IO Module := do
  let m ← decode name wire
  require s!"{name}: {repr r}" ((recover s m r).any (validates m))
  require s!"{name}: original" (stage s wire [] && !stage s wire [1])
  require s!"{name}: substituted entry" (!checkSourceModule {s with entry := ⟨[],[bytes "other"]⟩} m)
  return m

-- Regenerate the middle link and candidate from the changed bytes. Even
-- an exact, independently decodable identity batch cannot fix a bad
-- lowering. No stale digest, decoder failure or sidecar is involved.
private def refuse (name : String) (s : Selection) (bad : List Nat) : IO Module := do
  let m ← decode name bad
  require s!"{name}: regenerated pair" (Oath.BIR.Generic.Batch.validate [] bad bad)
  require s!"{name}: refused" (!release s ⟨bad,bad,[]⟩)
  return m

private def changed (name : String) (s : Selection) (m : Module) (bad : List Nat)
    (block pc : Nat) (want : Action) : IO Unit := do
  let site : Site := ⟨m.entry,block,pc⟩
  let other ← refuse name s bad
  require s!"{name}: changed operation" ((fetch m.image.code site).any (·.action != want) &&
    (fetch other.image.code site).any (·.action == want))

private def link (cmd path ns name : String) (out : System.FilePath) (report : Bool) : IO (List Nat) := do
  let fn := ns ++ "." ++ name
  let base := out.toString
  let args := if report then #["refute",path,fn,"--json","--emit-bir","--out",base ++ ".ocv"]
    else #["goals",path,fn,"--safety","--json","--plan-out",base]
  let r ← IO.Process.output {cmd,args}
  require s!"{fn}: {r.stderr} {r.stdout}" (r.exitCode == (if report then 1 else 0))
  file (base ++ (if report then ".bir" else "/original.bir"))

-- Compile a second source with the same symbol. Accept the new link
-- against its own source and refuse it against the consumer's selection.
private def regenerate (cmd path ns name : String) (dir : System.FilePath)
    (label before after : String) (report : Bool) : IO Module := do
  let text ← IO.FS.readFile path
  let other := dir / (label ++ ".blood")
  require s!"{label}: locate source" (text.contains before)
  IO.FS.writeFile other (text.replace before after)
  let bad ← link cmd other.toString ns name (dir / label) report
  require s!"{label}: changed selection" (check (← direct other.toString ns name) bad)
  refuse label (← direct path ns name) bad

private inductive Result where
  | word (n : Nat)
  | trap (kind : Nat) (origin : Option Nat)
  | denied
  deriving BEq, Repr

private def target (p : Code) : Nat → Config → Option Result
  | _,(.stop _ (.returned (.word v)),_) => some (.word v)
  | _,(.stop _ (.trap k o none),_) => some (.trap k o)
  | _,(.stop _ .denied,_) => some .denied
  | n+1,i@(.run ..,_) => target p n (Oath.Source.Control.advance p i)
  | _,_ => none

-- Twelve consecutive assignments reuse the preceding word on both sides.
-- Exercise the two source readings and the exact operand of the last add.
private def sharedWord : IO Unit := do
  let s ← direct "Checks/source/fold_bits.blood" "example" "fold_bits"
  let wire ← faultBytes "source/fold_bits"
  let m ← validate "shared word" s .scalar wire
  let some (.scalar f _ d) := recover s m .scalar | throw (IO.userError "shared source")
  require "shared word entry" (Oath.Source.Scalar.check s wire && Oath.Source.Control.check s wire &&
    (recover s m .control).any (validates m) && checkWords s wire [64] && !checkWords s wire [32])
  let x := fun (_ : Nat) => 0x8200071900021203
  let expected := 0x080e161e0000001e
  for mode in [Oath.BIR.Mode.contract,.frozen] do
    let mut state := Oath.Source.Control.State.run d.fn x [] [] d.body.body
    for _ in [:128] do
      let some next := Oath.Source.Control.step d.db mode state | break
      state := next
    let .stop (.returned word) := state | throw (IO.userError "shared control result")
    let start := Oath.Source.Scalar.entry m.entry f x {memory := .empty,mode}
    require "shared word observations" (word == expected && f.eval mode x == some (.returned expected) &&
      target m.image.code 128 start == some (.word expected))
  -- r87 is the shifted result, r86 its unshifted input. Both are live u64s.
  let some i := fetch m.image.code ⟨m.entry,0,101⟩ | throw (IO.userError "missing add")
  let .guard (.arithmetic dst t .add a 87) .proved := i.action | throw (IO.userError "expected r87")
  require "encoded add operand" (wire[i.stop-1]? == some 87)
  let bad := wire.set (i.stop-1) (87 ^^^ 1)
  changed "shared operand" s m bad 0 101 (.guard (.arithmetic dst t .add a 86) .proved)
  require "shared operand binding" (!Oath.Source.Scalar.check s bad && !Oath.Source.Control.check s bad &&
    !checkWords s bad [64])

open Oath.Source.Scalar in
private def lastValue : Tree → Option Value
  | .perform _ _ _ k => lastValue (k ())
  | .ret v => some v
  | _ => none

-- Each right hand side uses the previous version twice. The two
-- prefixes are computed separately. In the unequal case the first
-- difference is after the whole shared prefix.
private def twins (cmd : String) (dir : System.FilePath) : IO Unit := do
  for (name,n,extra,nodes,answer) in [("twin30",30,"",93,0),
      ("ne_twin24",24,"a = a ^ 1\nb = b ^ 2\n",77,1)] do
    let path := (dir / (name ++ ".blood")).toString
    let steps := (List.range n).map fun i =>
      s!"a = a ^ (a >> {i+1})\nb = b ^ (b >> {i+1})\n"
    IO.FS.writeFile path (s!"namespace example\npub fn {name}(x: u64) -> u64 " ++
      "{\nlet a = x\nlet b = x\n" ++ String.join steps ++ extra ++ "(a ^ b) >> 1\n}\n")
    let s ← direct path "example" name
    let wire ← link cmd path "example" name (dir / name) false
    require s!"{name}: linked operands" (Oath.Source.Scalar.check s wire &&
      Oath.Source.Control.check s wire && checkWords s wire [64])
    let some f := Oath.Source.Scalar.source s | throw (IO.userError name)
    let some v@(.app _ (.app _ a b) _) := lastValue f.tree | throw (IO.userError name)
    require s!"{name}: equality, distinct nodes and result"
      (decide (a = b) == extra.isEmpty && (v.collect []).length == nodes &&
       f.eval .contract (fun _ => 5) == some (.returned answer))

-- These are evaluator checks. The expanded straight-line BIR can exceed
-- the separate step budgets of the validators.
private def wide : IO Unit := do
  for n in [800,2000] do
    let steps := (List.range n).map fun i => s!"v = v ^ {i+1}\n"
    let code := "namespace example\npub fn wide(x: u64) -> u64 {\nlet v = x\n" ++
      String.join steps ++ "v\n}\n"
    let s : Selection := ⟨.linux64,⟨[],[bytes "example",bytes "wide"]⟩,[],[("input.blood",bytes code)]⟩
    let some f := Oath.Source.Scalar.source s | throw (IO.userError s!"wide{n}: source")
    let some v := lastValue f.tree | throw (IO.userError s!"wide{n}: result")
    let bounds := Oath.Source.Scalar.Intervals.interval [] v
    require s!"wide{n}: evaluation, distinct nodes and interval"
      (f.eval .contract (fun _ => 5) == some (.returned (5 ^^^ n)) &&
       (v.collect []).length == 2*n+1 && bounds.lo == 0 && bounds.hi == 2^64-1)

private def source (mode : Oath.BIR.Mode) : Nat → Oath.Source.Aggregate.State → Option Result
  | _,.stop (.returned (.word v)) => some (.word v)
  | _,.stop (.trap _ k o) => some (.trap k o)
  | _,.stop .denied => some .denied
  | n+1,i@(.run ..) => (Oath.Source.Aggregate.step mode i).bind (source mode n)
  | _,_ => none

private def compareRuns (name : String) (s : Selection) (r : Route) (m edited : Module)
    (args : List Datum) (expected : Result) : IO Unit := do
  let some (.indexed l) := recover s m r | throw (IO.userError name)
  let x := fun i => args[i]?.getD (.word 0)
  for mode in [Oath.BIR.Mode.contract,.frozen] do
    let want := if mode == .frozen && expected == .denied then Result.trap 4 (some 0) else expected
    let ans := source mode 4096 (.run m.entry x [] [] l.body)
    let j := Oath.Source.Aggregate.entry m.entry l.arity x {memory := .empty,mode}
    let old := target m.image.code 16384 j
    let new := target edited.image.code 16384 j
    require s!"{name} {repr mode}: source {repr ans}, BIR {repr old}, edit {repr new}, want {repr want}"
      (args.length == l.arity && ans == some want && old == ans && new == ans)

private def patch (m : Module) (wire : List Nat) (site : Site) : IO Pair := do
  let some i := fetch m.image.code site | throw (IO.userError "missing site")
  let .guard c .checked := i.action | throw (IO.userError "expected checked operation")
  let request : Request := ⟨site,i.frame,c,i.origin,i.fields⟩
  let dst := i.fields.foldl (fun w f => w.set f.first c.tags.2) wire
  return ⟨wire,dst,[request]⟩

-- A comparison can bound a subtrahend through another variable. Check
-- both branch polarities and keep signed comparisons out of this order.
private def inequalities : IO Unit := do
  for w in [8,16,32,64] do
    let t := Oath.BIR.Generic.Integer.mk w false
    let arg := Oath.Source.Scalar.Value.arg (.number t)
    let lit := Oath.Source.Scalar.Value.lit (.number t)
    let app := Oath.Source.Scalar.Value.app
    let shr := app (.checked t .shr) (arg 0) (lit 1)
    let mask := app (.binary t .land)
    for (a,b) in [(arg 0,mask (arg 0) (arg 1)),(arg 0,shr),(arg 0,mask shr (arg 1))] do
      require s!"u{w} monotone subtraction"
        (Oath.Source.Scalar.guarded [] a b (.checked t .sub) &&
          !Oath.Source.Scalar.guarded [] b a (.checked t .sub))
    for signed in [false,true] do
      let u := {t with signed}
      let x := arg 0
      let y := arg 1
      let z := arg 2
      let facts := [(app (.binary u .le) x y,true),(app (.binary u .lt) z y,false)]
      let fs := Bounds.assumeTest [] (Bounds.expr (.binary u .le) (.input 0) (.input 1)) true
      let fs := Bounds.assumeTest fs (Bounds.expr (.binary u .lt) (.input 2) (.input 1)) false
      require s!"u{w} transitive comparison, signed={signed}"
        (Oath.Source.Scalar.guarded facts z x (.checked t .sub) == !signed &&
          Oath.Source.Control.inferred facts z x (.checked t .sub) == !signed &&
          Bounds.inferred fs t .sub (.input 2) (.input 0) == !signed &&
          !Bounds.inferred fs t .sub (.input 0) (.input 2))
    for (op,a,b) in [(Arithmetic.div,1,0),(.rem,1,0),(.shl,1,w),(.shr,1,w+1),
        (.mul,t.modulus/2,2),(.add,t.modulus-1,1),(.sub,0,1)] do
      require s!"u{w} guard boundary {op.tags.1}"
        (!Oath.Source.Scalar.guarded [] (lit a) (lit b) (.checked t op) &&
         !Oath.Source.Control.inferred [] (lit a) (lit b) (.checked t op) &&
         !Bounds.inferred [] t op (.word a) (.word b))

private def unsignedLink (cmd : String) (dir : System.FilePath) (label : String)
    (width : Nat) (body : String) (report : Bool) : IO (Selection × List Nat) := do
  let path := (dir / (label ++ ".blood")).toString
  let ty := s!"u{width}"
  IO.FS.writeFile path s!"namespace unsigned\n@oath\npub fn apply(x: {ty}, y: {ty}) -> {ty} {body}\n"
  return (← direct path "unsigned" "apply",← link cmd path "unsigned" "apply" (dir / label) report)

-- Check the actual inferred rows, including the loop's back edge. An
-- unrelated failed postcondition exposes the original link even where
-- the separate safety-plan producer cannot yet prove the subtraction.
private def inferredGuards (cmd : String) (dir : System.FilePath) : IO Unit := do
  let (s,wire) ← unsignedLink cmd dir "shifts" 64 "{ let k = 63u64; (x >> k) ^ (y << 1) }" false
  let m ← validate "copied and immediate shift counts" s .numeric wire
  require "two inferred unsigned shifts" (Oath.Source.Numeric.check s wire &&
    (m.image.code.filter (fun (_,i) => i.action matches .guard _ .proved)).length == 2)
  let w := 32
  let cases : List (String × List Arithmetic × Route × Bool) := [
    (s!"\{ (x % {w}) ^ (y / {w}) }",[.rem,.div],.scalar,false),
    (s!"\{ (x << (y & {w-1})) ^ (y >> (x >> {w-w.log2})) }",[.shl,.shr,.shr],.scalar,false),
    (s!"\{ (x & {w-1}) * (y & {w-1}) + {w} }",[.mul,.add],.scalar,false),
    ("{ if y <= x { x - y } else { 0 } }",[.sub],.scalar,false),
    ("ensures { r => r != 0 } { x - ((x >> 1) & y) }",[.shr,.sub],.scalar,true),
    (s!"\{ let i = 0u{w}; let r = y; while i < {w} \{ r = r ^ (x >> i); i += 1 }; r }",
      [.shr,.add],.control,false)]
  for ((body,ops,r,report),i) in cases.zipIdx do
    let (s,wire) ← unsignedLink cmd dir s!"inferred{i}" w body report
    let m ← validate body s r wire
    let actual := m.image.code.filterMap fun (_,j) => do
      let .guard (.arithmetic _ _ op ..) .proved := j.action | none
      return op
    require s!"{body}: inferred arithmetic" (actual == ops)
    for route in [Route.integer,.mixed] do
      require s!"{body}: {repr route}" ((recover s m route).any (validates m))

-- Use the compiler's checked instruction and its own field coordinates.
-- Re-decode the forged link and verify that the tag changed in isolation.
private def forgedGuards (cmd : String) (dir : System.FilePath) : IO Unit := do
  let ops := [("+",Arithmetic.add),("-",.sub),("*",.mul),
       ("/",.div),("%",.rem),("<<",.shl),(">>",.shr)]
  for (token,op,width,rhs) in (ops.map fun (t,k) => (t,k,8,"y")) ++
      [("<<",.shl,64,"64"),(">>",.shr,64,"65")] do
    let label := s!"guard{op.tags.1}_{width}"
    let (s,wire) ← unsignedLink cmd dir label width s!"\{ x {token} {rhs} }" true
    let m ← validate token s .scalar wire
    require s!"{label}: checked arithmetic" (Oath.Source.Numeric.check s wire)
    let [(site,i)] := m.image.code.filter (fun (_,i) => i.action matches .guard ..)
      | throw (IO.userError s!"{token}: expected one checked guard")
    let .guard c@(.arithmetic _ _ k ..) .checked := i.action | throw (IO.userError token)
    let pair ← patch m wire site
    require s!"{token}: exact guard edit" (op == k &&
      Oath.BIR.Generic.Batch.validate pair.requests wire pair.candidate)
    let other ← refuse token s pair.candidate
    require s!"{token}: unjustified proved tag"
      ((fetch other.image.code site).any (·.action == .guard c .proved) &&
        !Oath.Source.Scalar.check s pair.candidate && !Oath.Source.Control.check s pair.candidate &&
        !Oath.Source.Numeric.check s pair.candidate && !checkWords s pair.candidate [width,width])

private def releases (cmd : String) (dir : System.FilePath) : IO Unit := do
  let root := "../release-examples/"
  let reference := "prime_count_reference.blood"
  let pin := "3a5cc25d8439c4da2da87cf6cd76056cbc633755e25e594c0d053cf16485b362"
  -- Keep the lock and its captured proof closure out of the checkout.
  -- Both counts use the same deterministic, flat mathematical library.
  let trial := dir / "trial"
  IO.FS.createDirAll trial
  for leaf in [reference,"prime_count_reference.proof"] do
    IO.FS.writeBinFile (trial / leaf) (← IO.FS.readBinFile (root ++ leaf))
  for entry in ← (System.FilePath.mk (root ++ "prime")).readDir do
    if entry.path.extension == some "proof" then
      IO.FS.writeBinFile (trial / entry.fileName) (← IO.FS.readBinFile entry.path)
  for (pkg,name,filename,block,pc) in [("prime","prime_count_efficient","prime_count_efficient.blood",8,13),
      ("","prime_count_reference",reference,6,2),("search","binary_search","export.blood",3,6)] do
    let base := (dir / name).toString
    let path := root ++ (if pkg.isEmpty then filename else pkg)
    let s ← if pkg.isEmpty then direct path "direct" name else do
      pure (Selection.mk .linux64 ⟨bytes "example",[bytes "example",bytes name]⟩
        [("package.blood",← file (path ++ "/package.blood"))] [(filename,← file (path ++ "/" ++ filename))])
    let project := if pkg.isEmpty then trial else dir / pkg
    if !pkg.isEmpty then
      IO.FS.createDirAll project
      for entry in ← (System.FilePath.mk path).readDir do
        if entry.path.extension == some "proof" || entry.fileName ∈ ["package.blood",filename] then
          IO.FS.writeBinFile (project / entry.fileName) (← IO.FS.readBinFile entry.path)
    let prime := pkg != "search"
    if prime then
      let fn := (if pkg.isEmpty then "direct." else "example.") ++ name
      let pinned ← IO.Process.output {cmd,args := #["pin",(trial / reference).toString,
        "--as",fn,"--project",project.toString,"--witness","5"]}
      require s!"{name}: pin {pinned.stderr} {pinned.stdout}"
        (pinned.exitCode == 0 && pinned.stdout.trimAscii.toString == pin)
    let extra := if prime then #["--expect-oath",pin] else #[]
    let src := if pkg.isEmpty then project / filename else project
    let args := #["prove",src.toString,"--emit-bir","--out",base ++ ".okp","--budget","0",
      "--opt",s!"0.{block}.{pc}","--json"] ++ extra
    let res ← IO.Process.output {cmd,args}
    require s!"{name}: {res.stderr} {res.stdout}" (res.exitCode == 0)
    let wire ← file (base ++ ".bir")
    let route := if pkg.isEmpty then Route.integer else .mixed
    let m ← validate name s route wire
    let pair ← patch m wire ⟨m.entry,block,pc⟩
    let report ← IO.ofExcept (Lean.Json.parse res.stdout)
    let opt ← IO.ofExcept (report.getObjVal? "optimization")
    for (key,bs) in [("original_sha256",wire),("candidate_sha256",pair.candidate)] do
      let digest ← IO.ofExcept (opt.getObjValAs? String key)
      require s!"{name}: {key}" (digest == Oath.BIR.Pin.hex (Oath.sha256 ⟨(bs.map Nat.toUInt8).toArray⟩))
    require s!"{name}: edit" (release s pair && !release s {pair with requests := []})
    let leaf : Oath.Ground.GroundGate.Leaf := ⟨bytes name,[],"x86_64-unknown-linux-gnu",
      ⟨wire,wire,[]⟩,pair⟩
    let key : Oath.Ground.GroundGate.Key :=
      ⟨Oath.Ground.GroundGate.linux,[1],[2],s.sources,[name],[leaf]⟩
    let changed := {leaf with release := {pair with requests := []}}
    require s!"{name}: consumer key" (forKey key s.entry s.descriptors leaf &&
      !forKey key s.entry s.descriptors {leaf with unit := []} &&
      !forKey {key with leaves := [changed]} s.entry s.descriptors changed)
    let edited ← decode name pair.candidate
    if prime then
      compareRuns name s route m edited [.word 17] (.word 7)
      compareRuns name s route m edited [.word 10000001] .denied
    else
      compareRuns name s route m edited [.slice 32 [2,5,5,19,100],.word 5] (.word 1)
      compareRuns name s route m edited [.slice 32 [],.word 1] (.word 0)
      let _ ← refuse "elided load without evidence" s pair.candidate

private def latches (cmd : String) (dir : System.FilePath) : IO Unit := do
  let path := "Checks/source/compose.blood"
  for name in ["outer","leave","closed"] do
    let s ← direct path "compose" name
    let wire ← link cmd path "compose" name (dir / name) true
    let m ← validate name s .integer wire
    if name == "closed" then
      -- 0.0.28 leaves this increment checked. Reconstruct the genuine
      -- NoWrap form too, including the equality exit at UINT32_MAX.
      let pair ← patch m wire ⟨m.entry,6,2⟩
      let edited ← validate "inclusive latch" s .integer pair.candidate
      compareRuns name s .integer m edited [.word 0xfffffffe,.word 0xffffffff] (.word 0xffffffff)
    else
      let args := if name == "outer" then [Datum.word 3,.word 4] else [.word 3]
      compareRuns name s .integer m m args (.word 3)

private def neutral (cmd : String) (dir : System.FilePath) : IO Unit := do
  let path := "Checks/x64llvm/neutral.blood"
  let s ← direct path "example" "neutral"
  let wire ← link cmd path "example" "neutral" (dir / "neutral") false
  let m ← validate "neutral" s .numeric wire
  let some (.numeric f _) := recover s m .numeric | throw (IO.userError "numeric reader")
  for (op,kind) in ["* 1.0","+ -0.0","- 0.0","/ 1.0"].zipIdx do
    let bad ← regenerate cmd path "example" "neutral" dir s!"elide{kind}" s!"(x {op})" "x" false
    let x := fun i (_ : Nat) => if i == 0 then 0x7f800001 else kind
    for mode in [Oath.BIR.Mode.contract,.frozen] do
      let j := Oath.Source.Numeric.entry m.entry f x {memory := .empty,mode}
      require op (target m.image.code 128 j == some (.word 0x7fc00000) &&
        target bad.image.code 128 j == some (.word 0x7f800001))

private def fixtures (cmd : String) (dir : System.FilePath) : IO Unit := do
  let scalars := "Checks/source/scalars.blood"
  let memory := "Checks/source/memory.blood"
  let control := (dir / "control.blood").toString
  writeMarked control (← IO.FS.readFile "Checks/source/control.blood") "caller"
  for (path,ns,name,route,report) in [(scalars,"scalar","ordered",Route.scalar,true),
      (scalars,"scalar","gate",.scalar,true),(control,"control","caller",.control,true),
      (memory,"memory","fields",.aggregate,false),(memory,"memory","present",.aggregate,false),
      (memory,"memory","view_byte",.aggregate,false),(memory,"memory","buffers",.aggregate,false),
      ("Checks/source/numeric/lanes.blood","numbers","lanes",.numeric,false),
      ("Checks/wasm/llvm/neutral.blood","llvm","neutral",.numeric,false)] do
    let s ← direct path ns name
    let wire ← link cmd path ns name (dir / (ns ++ name)) report
    let m ← validate name s route wire
    match name with
    | "ordered" =>
      let bad ← regenerate cmd path ns name dir "reordered" "let a = x + 1\n    let b = x / d"
        "let b = x / d\n    let a = x + 1" true
      let some (.scalar f ..) := recover s m .scalar | throw (IO.userError name)
      for mode in [Oath.BIR.Mode.contract,.frozen] do
        let j := Oath.Source.Scalar.entry m.entry f (fun i => if i == 0 then 255 else 0) {memory := .empty,mode}
        require "first fault" (target m.image.code 32 j == some (.trap 0 (some 1)) &&
          target bad.image.code 32 j == some (.trap 1 (some 1)))
    | "gate" =>
      discard <| refuse "substituted entry" (← direct path ns "ordered") wire
      discard <| regenerate cmd path ns name dir "unguarded" "requires x != 0" "" true
    | "fields" =>
      changed "other field" s m ((wire.set 498 2).set 507 2)
        0 8 (.extract 6 (.slot 2) [(.record 1,2)])
    | "view_byte" =>
      changed "length as index" s m ((wire.set 509 1).set 522 1)
        2 3 (.guard (.load 6 4 1 ⟨8,.slice none⟩) .checked)
    | "buffers" =>
      let (owner,slot) ← bufferDropOffsets wire m
      changed "skip owner 3 and drop 2 twice" s m ((wire.set owner 2).set slot 2)
        2 0 (.drop 2)
    | "lanes" =>
      changed "from_array order" s m ((wire.set 0x21b 1).set 0x21c 0)
        0 4 (.array 4 (some 32) [1,0,2,3])
    | _ => pure ()

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  inequalities
  sharedWord
  wide
  for (path,ns,name,r) in [("scalars","scalar","ordered",Route.scalar),
      ("control","control","caller",.control),("memory","memory","fixed",.aggregate),
      ("numeric/lanes","numbers","lanes",.numeric)] do
    let s ← direct s!"Checks/source/{path}.blood" ns name
    let key := if r == .aggregate then "memory/" else if r == .numeric then "numeric/" else ""
    let _ ← validate name s r (← faultBytes s!"source/{key}{name}")
  let override ← IO.getEnv "OATH_BLOOD"
  let cmd := override.getD "../build/bin/bloath"
  if override.isSome || (← System.FilePath.pathExists cmd) then
    twins cmd dir
    inferredGuards cmd dir
    forgedGuards cmd dir
    releases cmd dir
    latches cmd dir
    neutral cmd dir
    fixtures cmd dir
    IO.println "Checked shared word composition, two twin links, two wide evaluations, seven inferred links, nine forged guards, three release edits, three latches and ten live lowerings"
  else IO.println "Checked source composition on five frozen links including shared word operands"

end Checks.Source.ComposeTests
