import Checks.Loops
import Checks.Counter
import Oath.BIR.Validate

/- Exercise actual compiler output, including a candidate with the same
   module and entry name but different behavior. The standalone process
   gets only graphs, BIR and the consumer's selection. -/
namespace Checks.Direct
open Oath Oath.BIR

private def host := "x86_64-unknown-linux-gnu"
private def pin := "38f421d541adaf2eff6f6e04f8907e095c5d11a3c3045ae546928a47efd9ca5e"
private def original := "oath_input:probe.original"
private def copy := "oath_input:probe.copy"
private def extent := "oath_input:probe.extent"
private def octets (s : String) := s.toList.map Char.toNat

private def bytes (r : Runner) (name : String) : IO (List Nat) := do
  return (← Frame.readFile (r.dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat

private def standalone (cmd : String) (args : Array String) (code : UInt32) : IO Unit := do
  let env := #[("PATH",some "/nonexistent"),("LEAN_NUM_THREADS",some "1")]
  let out ← IO.Process.output {cmd,args,inheritEnv := false,env}
  require s!"standalone {args}: {out.stdout} {out.stderr}" (out.exitCode == code &&
    (if code == 0 then out.stdout.startsWith "CHECKED BIR" else out.stderr.startsWith "REJECTED (BIR)"))

private def produce (cmd : String) (args : Array String) (code : UInt32 := 0) : IO String := do
  let out ← IO.Process.output {cmd,args}
  require s!"Blood {args}: {out.stdout} {out.stderr}" (out.exitCode == code)
  return out.stdout.trimAscii.toString

private def damage (r : Runner) (name : String) (g : Graph) : IO Graph := do
  raw r name g true
  let i := g.length-1
  let bad := g.set i {g[i]! with proofs := [[.con .zero]]}
  raw r s!"{name}: invalid final proof" bad false
  return bad

private def equality (r : Runner) (lean blood : String) : IO Unit := do
  let file := "Checks/direct/original.blood"
  let path := (r.dir / "copy").toString
  let wrong := (r.dir / "wrong").toString
  let hash ← produce blood #["pin",file,"--hash-only","--witness","6"]
  require "reference pin" (hash == pin)
  let args := #["--expect-oath",pin,"--witness","6","--budget","0","--emit-bir","--out"]
  let _ ← produce blood (#["equiv",file,"probe.original","Checks/direct/copy.blood","probe.copy"] ++
    args.push (path ++ ".ogp"))
  let _ ← produce blood (#["prove","Checks/direct/off_by_one.blood","probe.copy","--reference",file,
    "--proof","Checks/direct/copy.proof","--counterexample","9"] ++ args.push (wrong ++ ".ocv")) 1
  let a ← bytes r "copy.ref"
  let b ← bytes r "copy"
  let u ← bytes r "wrong"
  let g ← graph r.dir "copy"
  let bad ← damage r "reference" g
  let q : Reference.Request := ⟨octets original,octets copy,.i64,.i64,⟨0,1000⟩,6⟩
  let use := Generic.Selection.direct q
  let link : Generic.Application := {wire := b,other := a,budget := 128}
  let check := Pin.verify (.reference q a)
  require "independent constructor, domain, signature, digest and reference bytes"
    (check use pin link g && !check {use with purpose := .mathematical} pin link g &&
     !check {use with arguments := .words [.u64] .i64 [6]} pin link g &&
     !check {use with arguments := .signed 5} pin link g &&
     !check {use with interval := some ⟨1,1000⟩} pin link g &&
     !check use (pin ++ "0") link g && !check use pin {link with other := b} g)
  require "reference identity, application and admission" (Validate.referenceHash q a == pin &&
    validateRecursiveReference q a b 512 g && !validateRecursiveReference q b a 512 g && !validateRecursiveReference q a u 512 g && !validateRecursiveReference q a b 512 g.dropLast)
  let .error msg := Validate.direct pin host original copy q.interval 6 bad a b []
    | throw (IO.userError "invalid direct proof accepted")
  require s!"direct graph diagnostic: {msg}" (msg.startsWith "graph check: category=" &&
    msg.contains s!" module={g.length-1} " && msg.contains " remaining=")
  for req in [{q with interval := ⟨0,999⟩},{q with interval := ⟨1,1000⟩},{q with input := .u64},
              {q with result := .u64},{q with witness := 1001},{q with reference := q.implementation},
              {q with implementation := q.reference}] do
    require "changed reference selection" (!validateRecursiveReference req a b 512 g)
  let args := #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
    "--expect-oath",pin,"--reference-entry",original,"--entry",copy,"--platform",host,
    "--domain","0:1000","--witness","6"]
  standalone lean args 0
  for (i,s) in [(3,path ++ ".bir"),(4,wrong ++ ".bir"),(6,pin ++ "0"),(8,copy),(10,original),
                (12,"wasm32-unknown-unknown"),(14,"0:999")] do
    standalone lean (args.set! i s) 1
  let recd ← Frame.readFile (wrong ++ ".ocv") Frame.maxGraphBytes
  let mismatch := Failure.mismatch 9 10
  let some proof := Counter.scalar recd pin 9 mismatch | throw (IO.userError "direct OCV2")
  let _ ← damage r "reference self-equality for OCV2" proof
  let diff := Generic.Specification.counterexample (.reference q a 9 9 mismatch)
  let point : Generic.Selection := ⟨.difference,.signed 9,some (.signed 6),some q.interval⟩
  let app := {link with wire := u,steps := 128}
  require "selected direct counterexample"
    (Pin.verify diff point pin app proof && !Pin.verify diff use pin app proof &&
     !Pin.verify diff point pin {app with other := b} proof &&
     !Pin.verify diff point pin {app with wire := b} proof && !Pin.verify diff point pin app g)
  require "both observations, point, graph and reference" (a == (← bytes r "wrong.ref") &&
    (Counter.scalar recd pin 8 mismatch).isNone && (Counter.scalar recd pin 9 (.mismatch 9 11)).isNone &&
    Generic.Counter.reference q 9 9 mismatch a u 512 128 proof (Graph.statements proof) && !Generic.Counter.reference q 9 9 mismatch a u 512 0 proof (Graph.statements proof) &&
    !Generic.Counter.reference q 8 9 mismatch a u 512 128 proof (Graph.statements proof) && !Generic.Counter.reference q 9 8 mismatch a u 512 128 proof (Graph.statements proof) &&
    !Generic.Counter.reference q 9 9 mismatch a b 512 128 proof (Graph.statements proof) && !Generic.Counter.reference q 9 9 mismatch a u 512 128 g (Graph.statements g) &&
    !Generic.Counter.reference q 9 9 (.mismatch 9 11) a u 512 128 proof (Graph.statements proof))

-- Change two adjacent stages without disturbing the prefix, dependencies,
-- signature, or any of the indices outside the quoted computation.
private def alterStages (nodes : Terms) : Option (Terms × Terms) := Id.run do
  for i in [:nodes.length] do
    let some (.app f inner) := nodes[i]? | continue
    let some (.app g arg) := nodes[inner]? | continue
    let some (.lam a _) := nodes[f]? | continue
    let some (.lam b _) := nodes[g]? | continue
    if f ≠ g && f < inner && nodes[a]? == some (.con .nat) && nodes[b]? == some (.con .nat) then
      return some ((nodes.set i (.app g inner)).set inner (.app f arg),nodes.set i (.app f arg))
  return none

-- The duplicated operand is the shifted state under the continuation
-- (index 1), or the shifted payload under the call result binder (index 0).
private def doubles (index : Nat) : Term → Bool
  | .app (.lam (.con .nat) (.app (.app (.glob 0) (.var 0)) (.var 0)))
      (.app (.app (.glob 78) (.var i)) _) => i == index
  | .app f a => doubles index f || doubles index a
  | .lam _ b => doubles index b
  | _ => false

private def diamond (depth : Nat) (pad : String) :=
  String.join <| (List.range depth).map fun i =>
    let op := if i % 2 == 0 then "&" else "|"
    s!"{pad}let a{i+1} = a{i} {op} a{i}\n"

private def replayShared (r : Runner) (lean blood name body : String) (loop : Bool)
    (array := false) : IO Unit := do
  let path := (r.dir / name).toString
  let file := path ++ ".blood"
  let target := "stages." ++ name
  let entry := "oath_input:" ++ target
  IO.FS.writeFile file ("namespace stages\n@oath\npub fn " ++ name ++ "(x: u8) -> u8 {\n" ++ body ++ "}\n")
  let hash ← produce blood #["pin",file,"--hash-only"]
  let proof := if loop then "Checks/direct/loopSplit.proof" else "Checks/direct/stages.proof"
  let _ ← produce blood #["prove",file,target,"--reference",file,"--expect-oath",hash,"--budget","0",
    "--proof",proof,"--emit-bir","--out",path ++ ".ogp"]
  let out ← produce blood #["proof","replay","--dag",path ++ ".ogs",path ++ ".ogp"]
  require s!"{name}: Blood Replay" (out.startsWith "REPLAYED")
  let side := Generic.Recursion.Side.recover (← bytes r name) (octets entry) 512
  require s!"{name}: expected BIR path" (match side with
    | some (.loop plan _) => loop && plan.cuts.any (fun cut =>
        !array || cut.cells.any (fun (_,k) => k matches .bytes 4))
    | some (.scalar ..) => !loop
    | _ => false)
  let start ← IO.monoMsNow
  standalone lean #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
    "--expect-oath",hash,"--reference-entry",entry,"--entry",entry,"--platform",host,
    "--domain","0:255","--witness","0"] 0
  let elapsed := (← IO.monoMsNow) - start
  require s!"{name}: standalone Replay took {elapsed} ms" (elapsed < 1000)

-- The two final shifts differ only after their shared left child. A
-- structural walk of that child would revisit all 2^26 paths.
private def sharedLeft (r : Runner) (lean blood : String) (loop : Bool) : IO Unit := do
  let name := if loop then "loopSplit" else "split"
  let depth := 26
  let before := if loop then "    let i = 0u8\n    while i < 1 {\n" else ""
  -- Inline the shifts on the back edge to stay within the 128-step path.
  let after := if loop then
    s!"        a0 = (a{depth} >> 1) | (a{depth} >> 2)\n" ++ "        i = 1\n    }\n    a0\n"
    else s!"    let p = a{depth} >> 1\n    let q = a{depth} >> 2\n    p | q\n"
  let steps := diamond depth (if loop then "        " else "    ")
  replayShared r lean blood name ("    let a0 = x\n" ++ before ++ steps ++ after) loop

-- Both byte-array constructors bind an index around the diamond. In
-- the last case the second store also reads the first store's result.
private def sharedBytes (r : Runner) (lean blood : String) : IO Unit := do
  let before := "    let buf = [x; 4]\n    let i = 0u8\n    while i < 1 {\n        let a0 = buf[0]\n"
  let steps := diamond 22 "        "
  for (name,update,index) in [
      ("loopStore","buf[0] = a22",0),
      ("loopFill","buf = [a22; 4]",0),
      ("loopStack","buf[0] = a22\n        buf[1] = buf[0]",1)] do
    let after := "        " ++ update ++ "\n        i = 1\n    }\n" ++ s!"    buf[{index}]\n"
    replayShared r lean blood name (before ++ steps ++ after) (loop := true) (array := true)

def sharing (r : Runner) (lean blood : String) : IO Unit := do
  sharedLeft r lean blood false
  sharedLeft r lean blood true
  sharedBytes r lean blood
  let file := (r.dir / "stages.blood").toString
  let path := (r.dir / "stages").toString
  let target := "stages.combine"
  let entry := "oath_input:" ++ target
  let steps := (List.range 16).map fun i => s!"    a = a | (a >> {1+i%7})\n"
  IO.FS.writeFile file ("namespace stages\n@oath\npub fn combine(x: u8) -> u8 {\n    let a = x\n" ++
    String.join steps ++ "    a\n}\n")
  let hash ← produce blood #["pin",file,"--hash-only"]
  let args := #[file,target,"--reference",file,"--expect-oath",hash,"--budget","0",
    "--proof","Checks/direct/stages.proof"]
  let _ ← produce blood (#["prove"] ++ args ++ #["--out",path ++ ".ogp","--emit-bir"])
  let _ ← produce blood (#["check"] ++ args)
  let g ← graph r.dir "stages"
  let a ← bytes r "stages"
  let q : Reference.Request := ⟨octets entry,octets entry,.u8,.u8,⟨0,255⟩,0⟩
  let some last := g.getLast? | throw (IO.userError "missing shared run")
  let [d] := last.spec | throw (IO.userError "expected one shared comparison")
  let some (swapped,skipped) := alterStages d.statement | throw (IO.userError "missing distinct stages")
  let bad := fun t => g.set (g.length-1) {last with spec := [{d with statement := t}]}
  require "exact shared root and stage order"
    (a == (← bytes r "stages.ref") && validateRecursiveReference q a a 512 g &&
      !validateRecursiveReference q a a 512 (bad swapped) && !validateRecursiveReference q a a 512 (bad skipped))
  standalone lean #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
    "--expect-oath",hash,"--reference-entry",entry,"--entry",entry,"--platform",host,
    "--domain","0:255","--witness","0"] 0
  let file := "Checks/direct/scopes.blood"
  let path := (r.dir / "scopes").toString
  let hash ← produce blood #["pin",file,"stages.iterate","--witness","1","--hash-only"]
  let _ ← produce blood #["prove",file,"stages.descend","--reference",file,"--reference-fn","stages.iterate",
    "--expect-oath",hash,"--witness","1","--proof","Checks/direct/scopes.proof","--budget","0",
    "--emit-bir","--out",path ++ ".ogp"]
  let m := Graph.statements (← graph r.dir "scopes")
  let some (.pi _ (.pi _ (.app (.app _ left) right))) := Generic.rootAt m (m.length-1)
    | throw (IO.userError "missing loop and recursive comparison")
  require "sharing under the loop continuation and recursive payload" (doubles 1 left && doubles 0 right)
  standalone lean #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
    "--expect-oath",hash,"--reference-entry","oath_input:stages.iterate","--entry","oath_input:stages.descend",
    "--platform",host,"--domain","1:1","--witness","1"] 0

private def recursive (r : Runner) (lean blood : String) : IO Unit := do
  let file := "Checks/direct/identity.blood"
  let path := (r.dir / "identity").toString
  let entry := "oath_input:demo.identity"
  let hash ← produce blood #["pin",file,"demo.identity","--hash-only"]
  let _ ← produce blood #["prove",file,"demo.identity","--reference",file,"--expect-oath",hash,
    "--proof","Checks/direct/identity.proof","--budget","0","--emit-bir","--out",path ++ ".ogp"]
  let args := #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
    "--expect-oath",hash,"--reference-entry",entry,"--entry",entry,"--platform",host,
    "--domain","0:0","--witness","0"]
  standalone lean args 0
  standalone lean (args.set! 14 "0:1") 1
  let g ← graph r.dir "identity"
  let a ← bytes r "identity"
  let c : Reference.Request := ⟨octets entry,octets entry,.u8,.u8,⟨0,0⟩,0⟩
  require "recursive reference: interval, signature and witness" (validateRecursiveReference c a a 128 g &&
    !validateRecursiveReference {c with interval := ⟨0,1⟩} a a 128 g &&
    !validateRecursiveReference {c with input := .u16} a a 128 g &&
    !validateRecursiveReference {c with witness := 1} a a 128 g)
  -- The same reference admits zero. Exercise both recursive implementations
  -- and an acyclic helper with a moved predicate through the standalone CLI.
  for label in ["id_helper","id_bool2","call_move_bool"] do
    let name := s!"demo.{label}"
    let out := (r.dir / s!"direct-{label}").toString
    let verdict ← produce blood #["prove","Checks/linked_calls.blood",name,"--reference",file,
      "--expect-oath",hash,"--proof","Checks/direct/identity.proof","--budget","0","--emit-bir","--out",out ++ ".ogp"]
    require s!"{name}: fresh linked image" (verdict.startsWith "PROVED" &&
      (← bytes r s!"direct-{label}") == (← faultBytes label))
    standalone lean #["--direct",out ++ ".ogs",out ++ ".ogp",out ++ ".ref.bir",out ++ ".bir",
      "--expect-oath",hash,"--reference-entry",entry,"--entry",s!"oath_input:{name}",
      "--platform",host,"--domain","0:0","--witness","0"] 0

private def marked (r : Runner) (lean blood : String) : IO Unit := do
  for name in ["extent","paint"] do
    let path := (r.dir / name).toString
    let file := s!"Checks/direct/{name}.blood"
    let _ ← produce blood #["prove",file,s!"probe.{name}","--budget","0","--emit-bir","--out",path ++ ".ogp"]
    let g ← graph r.dir name
    let bad ← damage r name g
    let a ← bytes r name
    if name == "extent" then
      let hash ← produce blood #["pin",file,"--hash-only"]
      let some sig := Generic.Entry.recover a (octets extent) | throw (IO.userError "slice signature")
      let desc : Generic.Entry.Pin := ⟨octets extent,a,sig,[0]⟩
      require "typed slice admission agrees with the Blood pin"
        (Pin.entry desc hash a && !Pin.entry {desc with witness := [1]} hash a &&
          !Pin.entry desc (hash ++ "0") a && !Pin.entry desc hash (a ++ [0]))
      let descriptor := #["--descriptor",path ++ ".bir","--entry",extent,"--platform",host,
        "--expect-oath",hash,"--witness","0"]
      standalone lean descriptor 0
      standalone lean (descriptor.set! 9 "1") 1
      standalone lean (descriptor.set! 7 (hash ++ "0")) 1
      standalone lean (descriptor.set! 3 copy) 1
      let args := #["--total",path ++ ".ogs",path ++ ".ogp",path ++ ".bir","--entry",extent,"--platform",host]
      standalone lean args 0
      standalone lean (args.push "--leaf" |>.push copy) 1
      let check := fun p n g => (Validate.total p n none g a []).isOk
      require "bare slice, entry, platform and proof" (check host extent g &&
        !check host copy g && !check "wasm32-unknown-unknown" extent g && !check host extent bad)
    else
      let hash ← produce blood #["pin",file,"--hash-only"]
      let target := "oath_input:probe.paint"
      let q : Reference.Request := ⟨octets target,octets target,.i64,.i64,⟨0,1⟩,0⟩
      require "owned byte update and bitwise reads" (Validate.referenceHash q a == hash &&
        (Validate.direct hash host target target q.interval 1 g a a []).isOk &&
        !(Validate.direct hash host target target q.interval 1 bad a a []).isOk)

-- No claim interpretation for either algorithm. The request names just
-- the two entries, the ABI, the domain, and a concrete admission witness.
private def primes (r : Runner) (dir : System.FilePath) : IO Unit := do
  let hash := "63e995392ccd1247ef783df76576b928d1bf0313f48c26460f114960c9e3e1f4"
  let trial := "oath_input:direct.trial"
  let packed := "oath_input:demo.packed"
  let mask := "oath_input:demo.mask"
  let q : Reference.Request := ⟨octets trial,octets packed,.i64,.i64,⟨0,10000000⟩,6⟩
  let read := bytes {r with dir}
  let a ← read "direct-trial"
  let b ← read "direct-packed"
  let u ← read "direct-mask"
  let self ← graph dir "direct-trial"
  let pair ← graph dir "direct-packed"
  require "same reference and original implementation bytes"
    (a == (← read "direct-trial.ref") && a == (← read "direct-packed.ref") &&
     a == (← read "direct-mask.ref") && b == (← read "packed") && u == (← read "mask"))
  require "direct prime reference, packed loop and entire interval"
    (Validate.referenceHash q a == hash && validateRecursiveReference (Generic.Counter.self q) a a 512 self && validateRecursiveReference q a b 512 pair &&
     checkGraph Graph.maxFuel self && checkGraph Graph.maxFuel pair &&
     !validateRecursiveReference q a b 512 self && !validateRecursiveReference (Generic.Counter.self q) a a 512 pair &&
     !validateRecursiveReference ({q with interval := ⟨0,1000000⟩} : Reference.Request) a b 512 pair &&
     !validateRecursiveReference ({q with witness := 10000001} : Reference.Request) a b 512 pair)
  let bad := {q with implementation := octets mask}
  let ocv ← Frame.readFile (dir / "direct-mask.ocv") Frame.maxGraphBytes
  let failure := Failure.mismatch 4 5
  let some g := Counter.scalar ocv hash 9 failure | throw (IO.userError "direct prime OCV2")
  let run : Generic.Application := {wire := u,other := a,budget := 512,steps := 512}
  let point : Generic.Selection := ⟨.difference,.signed 9,some (.signed 6),some q.interval⟩
  let verify := Pin.verify (.counterexample (.reference bad a 9 4 failure)) point hash
  require "direct v33 counterexample: shared reconstruction work and independent execution steps"
    (verify run g && !verify {run with budget := 256} g && !verify {run with steps := 0} g &&
      !verify {run with wire := b} g)
  require "direct prime OCV2 checks the reference theorem and re-evaluates both sides"
    (encodeGraph g == encodeGraph self && checkGraph Graph.maxFuel g &&
     !validateRecursiveReference bad a u 512 pair && Generic.Counter.reference bad 9 4 failure a u 512 512 g (Graph.statements g) &&
     !Generic.Counter.reference q 9 4 failure a b 512 512 g (Graph.statements g) && !Generic.Counter.reference bad 9 4 failure a u 512 512 pair (Graph.statements pair) &&
     !Generic.Counter.reference bad 9 3 (.mismatch 3 5) a u 512 512 g (Graph.statements g) &&
     !Generic.Counter.reference bad 9 4 (.mismatch 4 6) a u 512 512 g (Graph.statements g) && !Generic.Counter.reference bad 8 4 failure a u 512 512 g (Graph.statements g) &&
     (Counter.scalar ocv hash 9 (.mismatch 4 6)).isNone && (Counter.scalar ocv pin 9 failure).isNone)
  let some (lean,_) := r.executables | return
  for (name,target) in [("direct-trial",trial),("direct-packed",packed)] do
    let path := (dir / name).toString
    let args := #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
      "--expect-oath",hash,"--reference-entry",trial,"--entry",target,"--platform",host,
      "--domain","0:10000000","--witness","6"]
    standalone lean args 0
    if target == packed then
      for site in ["0.7.13","0.14.17"] do
        let opt := args ++ #["--opt",site]
        standalone lean opt 0
        standalone lean (opt.push (path ++ ".bir")) 1
    standalone lean ((args.set! 4 (dir / "direct-mask.bir").toString).set! 10 mask) 1
  IO.println "Checked the direct trial and packed runs on 0..10000000 and the mask mismatch at 9"

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  primes r dir
  let some (lean,blood) := r.executables | return
  equality r lean blood
  sharing r lean blood
  recursive r lean blood
  marked r lean blood
  IO.println "Checked Direct Blood-Reference Oaths, OCV2 disagreement, owned bytes and all-input slices"

end Checks.Direct
