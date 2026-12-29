import Checks.Loops
import Checks.CallCertificates
import Checks.LoopCertificates
import Oath.BIR.CheckedRoots
import Checks.Arrays
import Lean.Data.Json

/- Exercise the full linked v32 envelopes. Offsets are relative to the
   packed function, after variable-length hashes and the frame length. -/
namespace Checks.CallCertificates
open Oath Oath.BIR.Generic Oath.BIR.Generic.Scalar

private def link (bytes name : List Nat) : IO Recursion.Link := do
  let some a := Recursion.recover bytes name 128 | throw (IO.userError "missing recursive body")
  return a

private def execute (a : Recursion.Link) (n : Nat) (mode := BIR.Mode.frozen) : Option Scalars.Answer := do
  let p := a.image.image.code
  let last ← Arrays.drive p 100000 (start a.plan.signature (values [n]) mode)
  Scalars.run p last 0

private def malformed (bytes name : List Nat) (offset : Nat)
    (edits : List (String × Nat × Nat)) : IO Unit := do
  for (label,i,v) in edits do
    require label (Recursion.recover (bytes.set (offset+i) v) name 128).isNone

private def recursiveContract (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "recede" 10
  require "recede: kernel fixture" (bytes == (← faultBytes "recede"))
  let f ← frameStart bytes 22
  let p ← link bytes recede.name
  let (m,ps) ← contract dir "recede"
  let valid := Recursion.Contract.validate recede bytes
  require "recursive contract" (p.plan.cut.map (·.target) == some 0 && p.image.frames.length == 1 &&
    checkModule 2000000 m ps && valid 128 m && !valid 87 m && valid 88 m &&
    !Recursion.Contract.validate {recede with post := .predicate Certificates.zero} bytes 128 m &&
    !Recursion.Contract.validate {recede with witness := [2]} bytes 128 m &&
    !Loops.Contract.validate LoopCertificates.countdown bytes 128 m)
  for i in [:256] do
    let expected := if i == 0 then Scalars.Answer.denied else .word 1
    let run := p.body.run .contract (values [i])
    require s!"recede {i}: entry is outside the recursive depth"
      (execute p i .contract == some expected && run (i-1) == (if i == 0 then .denied else .returned 1) &&
       (i < 2 || run (i-2) == .fault))
  require "requires outside contract entry" (execute p 0 == some (.trap 4 (some 0)) &&
    Recursion.recur .contract false p.body.step 1 0 == .fault)
  -- Supply zero to the first recursive activation by decrementing by
  -- two. This violation cannot discharge the entry by exclusion.
  let bad := bytes.set (f+572) 2
  let q ← link bad recede.name
  let fault := Specification.counterexample (.contract recede [2] .requiresClause (some 14))
  let run : Application := {wire := bad,budget := 128,steps := 128}
  require "recursive contract and concrete nested trap"
    ((Specification.contract recede).validateWith {run with wire := bytes} [] m &&
      !(Specification.contract recede).validateWith run [] m &&
      fault.validateWith run [] m && !fault.validateWith {run with wire := bytes} [] m &&
      !fault.validateWith {run with steps := 0} [] m)
  require "nested precondition" (!Recursion.Contract.validate recede bad 128 m &&
    execute q 2 .contract == some (.trap 4 (some 14) (some 0)) &&
    q.body.run .contract (values [2]) 4 == .fault)
  let unchanged := bytes.set (f+572) 0
  require "nondecreasing recursive argument" (stationary unchanged 128 &&
    !Recursion.Contract.validate recede unchanged 128 m)
  malformed bytes recede.name f [("missing call destination",604,22),("missing target",605,1),
    ("wrong arity",606,0),("by-place",607,1),("uninitialized argument",608,14),
    ("mutable argument",609,1)]

private def siblings (bytes : List Nat) (g : Graph) : IO Unit := do
  let p ← link bytes bisect.name
  let f ← frameStart bytes 17
  let valid := fun wire => BIR.validateRecursive bisect wire 128 g
  require "sibling calls" (valid bytes && p.plan.cut.map (·.target) == some 1 &&
    p.image.frames.length == 2 && !p.body.pair)
  for (n,k) in [(0,1),(1,1),(2,2),(3,3),(5,4),(8,4),(67,8),(255,9)] do
    let run := p.body.run .frozen (values [n])
    require s!"both siblings share the smaller allowance: {n}"
      (execute p n == some (.word (2*n)) && run k == .returned (2*n) && run (k-1) == .fault)
  -- Both addends now read the last returned value.
  let stale := bytes.set (f+477) 14
  let q ← link stale bisect.name
  require "distinct sibling results" (execute q 3 == some (.word 8) && !valid stale)
  require "overwritten first result" (!valid (bytes.set (f+462) 10))
  -- Reversing the signed difference stays within machine range but
  -- leaves the nonnegative profile, even for the inferred opcode.
  for op in [1,28] do
    let edit := ((bytes.set (f+453) op).set (f+454) 12).set (f+455) 11
    let altered ← link edit bisect.name
    require "negative difference is outside profile" (!valid edit &&
      execute altered 3 == some (.word (2^64-2)) && altered.body.run .frozen (values [3]) 3 == .fault)
  -- Change both self calls and their mut row to target the entry. No
  -- direct self edge remains, but there is a two-function cycle.
  let cycle := ((bytes.set (f+412) 0).set (f+463) 0).set (f+492) 0
  require "mutual recursion" ((Recursion.recover cycle bisect.name 128).isNone &&
    (Scalar.recover cycle bisect.name 128).isNone)

private def tuples (bytes : List Nat) (g : Graph) : IO Unit := do
  let p ← link bytes split.name
  let a ← frameStart bytes 4
  let f ← frameStart bytes 23
  let valid := fun wire => BIR.validateRecursive split wire 128 g
  require "tuple helper" (p.plan.cut.map (·.target) == some 1 && p.body.pair &&
    p.plan.tables.map (·.2.result) == [.i64,.pair,.i64] && valid bytes)
  for n in [0,1,2,3,5,92,1000000,2^62-1] do
    require s!"pair result and remainder: {n}" (execute p n == some (.word (2*n)) &&
      p.body.run .frozen (values [n]) 64 == .returned (2*n))
  require "checked overflow in helper" (execute p (2^62) == some (.trap 0 (some 0)) &&
    p.body.run .frozen (values [2^62]) 64 == .fault)
  malformed bytes split.name a [("wrong call return",146,0),("wrong argument",150,1),
    ("missing projection ownership",163,0),("wrong copy destination",165,3),
    ("wrong ownership field",170,0),("wrong field",179,0),("non-i64 field",180,2)]
  malformed bytes split.name f [("tuple width",420,1),("tuple element",421,2),("tuple type",419,1),
    ("bad recursive target",496,3),("inconsistent projection",528,0),
    ("uninitialized tuple element",665,22),("duplicate mutation row",680,2)]
  require "one empty mutation row per distinct callee"
    (splitRows bytes [2,1] true && [[2,2],[1],[1,2,0],[1,0]].all (fun ids => splitRows bytes ids false))
  for edit in [(bytes.set (a+170) 0).set (a+179) 0, (bytes.set (f+519) 0).set (f+528) 0,
               (bytes.set (f+665) 18).set (f+666) 19, bytes.set (f+556) 3] do
    let q ← link edit split.name
    require "wrong pair or divisor" (execute q 5 != some (.word 10) && !valid edit)
  let unguarded := bytes.set (f+556) 0
  for op in [4,31] do
    let edit := unguarded.set (f+579) op
    let expected := if op == 4 then Scalars.Answer.trap 1 (some 18) else .gap (some 18)
    require "zero remainder divisor" (observed edit split.name 5 56 .frozen == some expected &&
      (Recursion.recover edit split.name 128).isNone)
  let edited := bytes.set (f+581) 13
  require "changing the remainder divisor invalidates the existing proof"
    ((Recursion.recover edited split.name 128).isSome && !valid edited)

private def pins (r : Runner) (a b : List Nat) (g : Graph) : IO Unit := do
  let valid := BIR.validateRecursivePair comparison a b 128
  let spec := Specification.equiv comparison
  require "recursive ordered comparison"
    (spec.validateWith {wire := b,other := a,budget := 128} g (Graph.statements g) &&
      !spec.validateWith {wire := a,other := b,budget := 128} g (Graph.statements g))
  require "recursive substitution" (valid g && !BIR.validateRecursivePair comparison b a 128 g)
  let root := g[10]!
  for deps in [[1,2,7,9],[1,2,3,9,7],[1,2,3,7,7],[1,2,3,7],[1,3,7,9]] do
    require "ordered recursive dependencies" (!valid (g.set 10 {root with deps}))
  let lib := g[3]!
  for (d,i) in lib.spec.zipIdx do
    if let some body := d.definition then
      let n := body.length
      let other := body ++ [.con .nat,.lam n (n-1),.con .zero,.app (n+1) (n+2)]
      let changed := g.set 3 {lib with spec := lib.spec.set i {d with definition := some other}}
      raw r s!"beta-expanded recursive {d.name}" changed true
      -- Only the operational definitions are semantic dependencies.
      -- Private totality lemmas remain subject to ordinary raw checking.
      let required := Recursion.Pin.all.any fun pin => (pin.entry 0).1 == i
      require s!"recursive pin {d.name}" (valid changed == !required)
  for (i,j) in [(7,1),(9,1),(10,0)] do
    let seg := g[i]!
    let some d := seg.spec[j]? | throw (IO.userError "missing recursive role")
    let spec := seg.spec.set j {d with statement := [.con .nat]}
    let changed := g.set i {seg with spec, proofs := seg.proofs.set j [.con .zero]}
    raw r s!"unrelated recursive role {i}" changed true
    require "wrong recursive conclusion" (!valid changed)

private def pin := "ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3"

private def mixed (r : Runner) (dir : System.FilePath) : IO Unit := do
  let some (_,blood) := r.executables | return
  let read := fun (name : String) => do
    return (← Oath.Frame.readFile (dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat
  for (a,b,left,right) in [("bisect","double",bisect,Certificates.double),
      ("repeated","split",LoopCertificates.repeated,split)] do
    let l := s!"../examples/oaths/{a}"
    let u := s!"../examples/oaths/{b}"
    let name := s!"{a}-{b}"
    let res ← IO.Process.output {cmd := blood, args := #["equiv",l ++ ".blood",s!"demo.{a}",
      u ++ ".blood",s!"demo.{b}","--oath",l ++ ".oath","--right-oath",u ++ ".oath",
      "--expect-oath",pin,"--left-proof",l ++ ".proof","--right-proof",u ++ ".proof",
      "--budget","0","--out",(r.dir / s!"{name}.ogp").toString]}
    require s!"{name}: {res.stdout} {res.stderr}" (res.exitCode == 0)
    let g ← graph r.dir name
    let x ← read a
    let y ← read b
    let c : Recursion.Comparison := ⟨left,right.name,right.witness⟩
    require s!"{name}: independent depths and admission witnesses" (checkGraph Graph.maxFuel g &&
      BIR.validateRecursivePair c x y 128 g &&
      !BIR.validateRecursivePair {c with rightWitness := right.witness+1} x y 128 g)

private def fresh (r : Runner) (label : String) : IO Unit := do
  let some (_,blood) := r.executables | return
  let frozen := ["bisect","split"].contains label
  let extra := ["recede_move","relay"].contains label
  let helper := ["top","reordered","arg_bool_caller","call_move_bool"].contains label
  let stem := if frozen then s!"../examples/oaths/{label}" else s!"../examples/{label}"
  let target := if label == "restricted" then "restricted.remaining" else s!"demo.{label}"
  let file := if helper || label == "recede_chain" then "Checks/linked_calls.blood"
    else if extra then "Checks/recursion.blood" else stem ++ ".blood"
  let src := #[file,target]
  let spec := if frozen then #["--oath",stem ++ ".oath","--expect-oath",pin] else #[]
  let out := (r.dir / (label ++ if frozen then ".ogp" else ".ocp")).toString
  let cache := #["--cache",(r.dir / s!"{label}-cache").toString]
  let run := fun (args : Array String) => do
    let res ← IO.Process.output {cmd := blood, args := args.push "--json"}
    require s!"{label}: {res.stdout} {res.stderr}" (res.exitCode == 0)
    IO.ofExcept (Lean.Json.parse res.stdout)
  let proof ← if label == "relay" || helper then pure #[] else if frozen then
      pure #["--proof",stem ++ ".proof","--budget","0"]
    else do
      let dump ← run (#["prove"] ++ src ++ #["--dump-obligations"])
      let key ← IO.ofExcept (dump.getObjValAs? String "subject")
      let text ← IO.FS.readFile (if extra || label == "recede_chain" then "../examples/recede.proof" else stem ++ ".proof")
      let path := r.dir / s!"{label}.proof"
      IO.FS.writeFile path ((text.replace "entry_KEY" s!"entry_{key.take 32}").replace
        "live_KEY" s!"live_{key.drop 32}")
      pure #["--proof",path.toString,"--budget","0"]
  let prove := #["prove"] ++ src ++ spec ++ cache
  let original ← run (prove ++ proof ++ #["--emit-bir","--out",out])
  let hit ← run (prove ++ #["--budget","0"])
  let replay ← run (#["replay"] ++ src ++ #[out] ++ spec)
  let key ← IO.ofExcept (original.getObjValAs? String "subject")
  let evidence ← IO.ofExcept (original.getObjVal? "proof")
  require s!"{label}: independent fresh, cached and source Replay"
    ((original.getObjValAs? Bool "cached").toOption == some false &&
     (hit.getObjValAs? Bool "cached").toOption == some true &&
     [original,hit,replay].all fun j => (j.getObjValAs? String "verdict").toOption == some "PROVED" &&
       (j.getObjValAs? String "subject").toOption == some key && (j.getObjVal? "proof").toOption == some evidence)
  let bytes := (← Oath.Frame.readFile (r.dir / s!"{label}.bir") 65536).data.toList.map UInt8.toNat
  require s!"{label}: kernel fixture" (bytes == (← faultBytes label))
  if frozen then
    let g ← graph r.dir label
    let c := if label == "split" then split else bisect
    require label (checkGraph Graph.maxFuel g && BIR.validateRecursive c bytes 128 g)
  else
    let (m,ps) ← contract r.dir label
    -- Blood proves and replays the original attachment above. Its direct
    -- conversion of 60 <= capacity(6) exceeds the Lean checker's reduction
    -- depth. Use remaining.proof's two sums for Lean and require the entire
    -- serialized specification to be byte-identical.
    let ps ← if label != "restricted" then pure ps else do
      let text ← IO.FS.readFile (r.dir / "restricted.proof")
      let shorter := text.replace "wider(6,add(8,8),60,refl,refl)"
        ("(fn(quarter: Fits(4,15)) => (fn(half: Fits(5,30)) => " ++
         "wide_sum(5,add(8,8),30,30,half,half,refl))" ++
         "(wide_sum(4,5,15,15,quarter,quarter,refl)))(le_refl(15))")
      let path := (r.dir / "restricted-sums").toString
      IO.FS.writeFile (path ++ ".proof") shorter
      let _ ← run (#["prove"] ++ src ++ #["--proof",path ++ ".proof","--budget","0","--out",path ++ ".ocp"])
      require "restricted: identical statements"
        ((← IO.FS.readBinFile (r.dir / "restricted.ocs")) == (← IO.FS.readBinFile (path ++ ".ocs")))
      pure (← contract r.dir "restricted-sums").2
    require label (checkModule 2000000 m ps)
    if helper then
      let c := if label == "call_move_bool" then moveBool else
        {relay with name := Certificates.nameBytes s!"oath_input:{target}"}
      require s!"{label}: recovered scalar entry and live roots" (c.validate bytes 128 m)
      return
    match label with
    | "recede_move" => require label (moveCases bytes fun w _ => Recursion.Contract.validate recedeMove w 128 m)
    | "recede_chain" => require label (callRows bytes 0 [1,0] [1,0] && callRows bytes 1 [2] [2] &&
        Recursion.Contract.validate recedeChain bytes 128 m)
    | "recede" => require label (Recursion.Contract.validate recede bytes 128 m)
    | "remaining" => require label (Certificates.remaining.validate bytes 128 m)
    | "restricted" => require label (restricted.validate bytes 128 m &&
        !{Certificates.remaining with name := restricted.name,witness := [5,0]}.validate bytes 128 m)
    | _ => require label (relay.validate bytes 128 m && observed bytes relay.name 1 28 .contract == some (.word 1) &&
        observed (bytes.set 438 24) relay.name 0 14 .contract == some (.trap 4 (some 0) (some 1)) &&
        !relay.validate (bytes.set 438 24) 128 m)

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  recursiveContract dir
  let a ← envelope dir "bisect" 1
  let b ← envelope dir "split" 2
  require "both linked kernel fixtures" (a == (← faultBytes "bisect") && b == (← faultBytes "split"))
  let g ← graph dir "bisect"
  siblings a g
  tuples b (← graph dir "split")
  pins r a b (← graph dir "bisect-split")
  mixed r dir
  for (label,c,n,steps,wrong,actual,answer) in
      [("rise",rise,2^63-1,21,2^63,Scalars.Answer.trap 0 (some 8),Answer.fault),
       ("field",field,5,28,1,.word 2,.returned 2)] do
    let bytes ← faultBytes label
    let altered ← faultGraph g label
    raw r s!"translator: {label}" altered true
    require label (matchesFault bytes c altered (Graph.statements altered) n wrong answer &&
      observed bytes c.name n steps .frozen == some actual &&
      !BIR.validateRecursive c bytes 128 altered)
  for label in ["recede","remaining","restricted","bisect","split","relay","recede_move","recede_chain",
                "top","reordered","arg_bool_caller","call_move_bool"] do
    fresh r label
  require "diamond and reordered blocks"
    (callRows (← faultBytes "top") 2 [4,3] [4,3] && callRows (← faultBytes "reordered") 0 [1,3,2] [1,2,3])
  require "Boolean argument types and conventions" (wrongArguments (← faultBytes "id_bool2") (← faultBytes "call_move_bool"))
  IO.println "Checked v32 calls, sibling results, tuple ownership, substitution, translator faults and recursive Replay"

end Checks.CallCertificates
