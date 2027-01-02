import Checks.ImportAudit
import Lean.Compiler.ImplementedByAttr
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Path
import OathKernel.Replay

/- From lean/: lake exe oath-replay-gate
   Add --cli .lake/build/bin/oath-replay for compiled file replay.
   The gate itself can run with only the native modules present. -/
namespace Checks.NativeReplayGate
open OathKernel OathKernel.Native OathKernel.GraphCheck OathKernel.Replay
open Adequacy (octets)

open Lean in
run_cmd
  let env := (← getEnv).setExporting false
  let family := `OathKernel.Replay
  Checks.auditImports env
  let mut reached : Std.HashSet Name := {family}
  for mod in env.header.moduleNames.reverse do
    unless reached.contains mod do continue
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for imp in env.header.moduleData[i.toNat]!.imports do
      reached := reached.insert imp.module
  for path in ← (System.FilePath.mk "OathKernel/Replay").walkDir do
    unless path.extension == some "lean" do continue
    let name ← moduleNameOfFileName path none
    unless reached.contains name && (env.getModuleIdx? name).isSome do
      throwError "not in replay umbrella: {name}"
  let mut localNames : Std.HashSet Name := {}
  let mut proofs : Nat := 0
  for (n, ci) in env.constants do
    let some k := env.getModuleIdxFor? n | continue
    let origin := env.header.moduleNames[k.toNat]!
    unless family.isPrefixOf origin || family.isPrefixOf n do continue
    localNames := localNames.insert n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Compiler.getImplementedBy? env n).isSome ||
        (getExternAttrData? env n).isSome then throwError "disallowed replay declaration {n}"
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do throwError "{n} depends on {ax}"
    if ci.isTheorem then proofs := proofs + 1
  -- Check dependency paths through the actual validator and theorem bodies.
  let check := fun (root : Name) (required : List Name) => do
    let mut pending := #[root]
    let mut seen : Std.HashSet Name := {root}
    for _ in [:localNames.size] do
      let some n := pending.back? | break
      pending := pending.pop
      let some decl := env.find? n | throwError "missing replay root {n}"
      for dep in decl.getUsedConstantsAsSet do
        if seen.contains dep then continue
        seen := seen.insert dep
        if localNames.contains dep then pending := pending.push dep
    for dep in required do
      unless seen.contains dep do throwError "{root} bypasses {dep}"
  check ``CLI.certificate [``Pin.check,``replayNativeOKP1,``replayNativeOKC1,``Adequacy.Comparison.check]
  check ``CLI.counter [``Counter.check,``Counter.decodeOCV1,``Counter.decodeOCV2,``Counter.decodeOCV3]
  check ``CLI.ground [``Ground.Wasm.replay,``Ground.X64.replay]
  check ``Counter.refutation [``Adequacy.Query.sound,``Oath.BIR.Generic.OCV.run_sound]
  check ``Counter.views_refuted [``LoopsAdequacy.View.reject]
  let common := [``Adequacy.Replay.checked,``GroundBridge.preserved,``BIR.Visits.rows_read]
  check ``Ground.Wasm.replayed (``Oath.Wasm.LLVM.Fallback.published ::
    ``Oath.Wasm.Replay.optimized :: ``Oath.Wasm.Replay.lowered :: common)
  check ``Ground.X64.replayed (``Oath.X64.LLVM.Fallback.published ::
    ``Oath.X64.Replay.optimized :: ``Oath.X64.Replay.shared :: common)
  for n in [``Ground.Wasm.short_budget_refused,``Ground.X64.short_budget_refused] do
    check n [``native_okp1_short_budget_refused,``native_okc1_short_budget_refused]
  for n in [``Ground.Wasm.residual_refused,``Ground.X64.residual_refused] do
    check n [``native_okp1_residual_refused,``native_okc1_residual_refused]
  logInfo m!"Native replay: {localNames.size} declarations, {proofs} theorems, \
    axioms within \{propext, Quot.sound}; import closure checked"

set_option backward.match.sparseCases false

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"native replay: {label}")

private def unhex (text : String) : IO Bytes := do
  let ns := ((text.replace "\n" "").toUTF8).data
  require "hex fixture" (ns.size % 2 == 0 &&
    ns.all (fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102)))
  let digit := fun (x : UInt8) => if x ≤ 57 then x-48 else x-87
  return (List.range (ns.size/2)).map fun i => (16 : UInt8) * digit ns[2*i]! + digit ns[2*i+1]!

-- Linked v33 captures from Blood 0.0.30. See e2ev/fixtures/NOTICE for
-- run_start (nicosuave/iceblood 8d16cc6) and the BSD and MIT notices.
-- The report adds `ensures { n => n <= 100 }` to the same mask.
private def contractBir := unhex r#"
4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b
6e6f776e2d6c696e75782d676e750100c4eebfa4c2e4caa1d101e2bc9deb989ccbcb93018ec4a6dfdaccdbcaf101ec8c
808bf8e8d4ef8d010300020201000000000000000100019d03b2010a0000000000000000000000000000000000000000
030000000000000400020104040000000000000000000000000000000102010003010001050000000102000000000101
010000000000000000000000000002050002000000000000000000020500000000000000000001066c6f63616c300001
00010300066c6f63616c3001020100000001066c6f63616c310100000000020574656d703201010000000a0101010101
010200010104000262300400010500000202ffff03000001020100000001042201000000000001030502010901000000
000103230200020000000100010262310501010300020001032503020000000103230100030000000102000402026400
00010205000100010122050100000000010005060118050400000106020301904e010002026232020001000007000000
010208000100010322080100000003080103000302623300040501000000000000000000ff00000101030000000a0000
000000000000000000000000040400000000000000000001000500000000000000000000000200000200000000010008
010000000100000100196578616d706c653a6578616d706c652e72756e5f73746172740000
"#

private def ocv1 := unhex r#"
4f435631814e567321a926eeb92bf29ba88f86202b2021cc549574a8c72bfb6bede74afb0101650111656e7375726573
5f76696f6c6174696f6e0001003f2dc0bf8e5b8c72fd266a054af7c49355bc3fc0e3a4157d9c53ce2a3bab673d
"#

private def linux := "x86_64-unknown-linux-gnu"

-- Both optimized library captures have identical bodies and two target strings.
private def library (web : Bool) : IO Bytes := do
  let target := bytes (if web then "wasm32-unknown-unknown" else linux)
  let triple := target.length.toUInt8 :: target
  let body ← unhex r#"
0100c4eebfa4c2e4caa1d101e2bc9deb989ccbcb93018ec4
a6dfdaccdbcaf101ec8c808bf8e8d4ef8d010200020200000000000000010001a001b201030000000000000100000100
0101030000000000000000000000000000000000000001066c6f63616c30000100010100066c6f63616c300102010000
000301010101000262300300010200000202ffff03000001020100000001012201000000000001000502010901000000
0302010000000000000000010972756e5f7374617274ff00000101010003000000000000000103000000000000010002
0100000100196578616d706c653a6578616d706c652e72756e5f7374617274000100000000
"#
  return [66,73,82,1,33] ++ triple ++ [2,0,0,0,0,0,2,9] ++ bytes "run_start" ++ triple ++ body

-- Coobyk/bzapfast 8101be4, packet_channels (Copyright 2026 Carmine
-- Paolino), as in ScalarAdequacyGate. All 256 u8 inputs are selected.
private def packet := unhex r#"
4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b
6e6f776e2d6c696e75782d676e750100f59b96a7ef9783d6a701b6a2fbbf80d6ace2ec01c2eeededdaf0ccd5dd01d6aa
f7bac293b3bc7e0400020002030100000000000000010001fb02b2010900000000000000000000000000000000000002
000000000500020100050000000000000000000000000000000000000000000201000200000000000000010101000201
0002000000000000000101010002010000000105010000000101000000000000000001066c6f63616c30000100020200
066c6f63616c30010201000000010574656d703102010000000901010101030202020205000262300500010400000200
040000010201000000010322010000000000010205020109010000000001050003020000000000010105040116020300
000104020300000102623102000107000602030100000001072301000600000004000202623202000106000502030200
000001062301000500000004000302623300000100040262340101010700010001002507010000030701000000000000
000000ff0000010102000009000000000000000000000000000505000000000000000000000002000002000000000001
000200000000000100000001000100000100070100000100226f6174685f696e7075743a6578616d706c652e7061636b
65745f6368616e6e656c730000
"#

-- Kyza/blxl 429149e, jxl/encode/modular.blood:190-192, mod_u32_at.
-- Same linked image and BSD 3-Clause terms as LoopsAdequacyGate.
private def viewBir := unhex r#"
4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7502000000000001187838365f36342d756e6b
6e6f776e2d6c696e75782d676e7501009bb5afd682da91bafc01feafcb94b4f3f8a041f9bd93f2e7c0c8d046a3dbd188
8cb79db18c01050002020701020301000000000000000100019403b20109000000000000000000000000000000000000
030000000000000500020500030000000000000000000000000002050002000000000000000102010002050003000000
00000000000000000102010002050000000109010000000102000000000000000002066c6f63616c30000200066c6f63
616c31010300010300066c6f63616c3002040100000001066c6f63616c31030201010000020574656d70320101000000
090203030401030101010500026230030001034001000000000102020001000102220201000000000101050303170201
000001030203000001026231020001080004020200000000010823020004000000040002026232030102050001000107
220501000000010206000001020501010105220600010205010100000001052302000600000004000302623300000100
040262340101010700020001002507020000030701000000000000000000ff0000010103000000090000000000000000
000200000005030000000000000002000002000000000001000300000000000000010000000100010000010007010000
01001d6f6174685f696e7075743a6578616d706c652e6d6f645f7533325f6174000100000000
"#

private def put (path : System.FilePath) (bs : Bytes) :=
  IO.FS.writeBinFile path ⟨bs.toArray⟩

private def invoke (exe : Option String) (args : List String) (accept : Bool) : IO Unit := do
  let some cmd := exe | return
  let out ← IO.Process.output {cmd,args:=args.toArray}
  if accept then
    require s!"{args.headD ""}: {out.stderr}" (out.exitCode == 0 && out.stdout.startsWith "CHECKED native")
  else
    require s!"{args.headD ""} accepted mutation: {out.stdout} {out.stderr}"
      (out.exitCode == 1 && out.stderr.startsWith "REJECTED (native replay)")

private def derivation (n : Nat) : Bytes :=
  let steps := (List.range n).flatMap fun i =>
    [({op:=38,a:=2,b:=4+3*i} : Row), {op:=65,a:=2,b:=5+3*i,c:=2*i,d:=2*i+1}]
  Job.singleProof ([{op:=33,a:=2,b:=2}] ++ steps ++ [{op:=31,a:=2*n}])

private structure Pair where
  oks : Bytes
  okp : Bytes
  okc : Bytes
  ticks : Nat

private def Pair.replays (z : Pair) (s : Subject) : List Adequacy.Replay :=
  [⟨s,z.ticks,z.oks,.okp1 z.okp⟩,⟨s,z.ticks,z.oks,.okc1 z.okc⟩]

private def pack (s : Subject) (pin proof : Bytes) (residual := 0) : IO Pair := do
  let some e := checkGraph workCap pin proof | throw (IO.userError "graph failed")
  let ticks := e.state.batch.ticks
  require "actual graph charge and obligations" (ticks > 1 && e.residual.length == residual)
  let some compact := Codec.pack .D ticks (pin,proof) | throw (IO.userError "codec D")
  let desc := Cert.descriptor s []
  let oks := checksum (nativeHeader ++ Cert.le 4 desc.length ++ desc ++ pin)
  let okp := checksum (bytes "OKP1" ++ Cert.le 4 pin.length ++ pin ++ proof)
  let okc := Cert.wire ⟨desc,Cert.digest pin,0,compact⟩
  require "both transports decode to graph" (decide (decodeNativeOKP1 okp ticks = some (pin,proof) ∧
    ((Cert.decode_cert okc).bind fun c => Codec.expand .D ticks c.compact) = some (pin,proof)))
  return ⟨oks,okp,okc,ticks⟩

private def prove (s : Subject) (tests : BIR.Visits.Tests) : IO Pair :=
  pack s (Job.singlePin (BIR.Visits.rows tests)) (derivation tests.length)

private def residual (s : Subject) (rows : List Row) : IO Pair := do
  let some last := rows.getLast? | throw (IO.userError "missing root")
  let nodes := rows.dropLast
  let alt := nodes ++ [{op:=16,a:=last.b,b:=1},last]
  let pin := [71,3,1,0,0,0,1,0] ++ JobAdapter.counts alt.length nodes.length 1 ++
    statement alt ++ List.replicate (mapBytes nodes.length + 2) 0
  pack s pin (Job.singleProof [{op:=32,a:=2,b:=last.b},{op:=31}]) 1

private def flip (bs : Bytes) (i : Nat) := bs.modify i (· ^^^ 1)

private def pins (exe : Option String) (dir : System.FilePath) : IO Unit := do
  let entry := "oath_input:example.packet_channels"
  let name := octets (bytes entry)
  let left : Adequacy.Program := ⟨← packet,80⟩
  -- The second build reverses a branch and swaps its two returns.
  let right := {left with wire:=((left.wire.set 332 21).set 355 2).set 382 1}
  let some l := left.recover name | throw (IO.userError "reference capture")
  let some r := right.recover name | throw (IO.userError "implementation capture")
  let c : Oath.BIR.Reference.Request := ⟨name,name,.u8,.u64,⟨0,255⟩,4⟩
  let q := Adequacy.Comparison.query c l r left right (Adequacy.Comparison.points c)
  let z ← prove q.subject q.columns
  let some s := decodeNativeOKS1 z.oks | throw (IO.userError "decode statements")
  let some key := nativeReferenceHash c left.wire s | throw (IO.userError "reference oath hash")
  let some scalar := nativeScalarHash s | throw (IO.userError "scalar oath hash")
  let some views := nativeViewHash s | throw (IO.userError "view oath hash")
  let some point := nativePointHash s | throw (IO.userError "point oath hash")
  require "separate identities" ([key,scalar,views,point].eraseDups.length == 4)
  let p : Pin := ⟨.scalar,s,scalar⟩
  require "exact pin" (p.check z.oks && !({p with digest:=point} : Pin).check z.oks)
  let alt := {s with expected := {s.expected with entry:=bytes "example:example.run_start"}}
  let some changed := encodeStatement alt | throw (IO.userError "alternate statement")
  require "different valid statement" ((decodeNativeOKS1 changed).isSome && !p.check changed)
  let other ← prove q.subject (q.columns ++ [(true,true)])
  require "different valid pin" ((decodeNativeOKS1 other.oks).isSome && !p.check other.oks)
  let grant ← residual q.subject q.job.root
  for a in z.replays q.subject do
    require "closed pin" (CLI.graph p a && CLI.reference c left right s key a)
    require "substituted reference" (!CLI.reference c right left s key a)
    require "substituted witness" (!CLI.reference {c with witness:=5} left right s key a)
    require "wrong subject" (!CLI.graph p {a with actual:=alt.expected})
    require "one tick short" (!CLI.graph p {a with budget:=z.ticks-1})
  for a in other.replays q.subject ++ grant.replays q.subject do
    require "substituted or open proof" (!CLI.graph p {a with statement:=z.oks})
  if let some cmd := exe then
    let some cert := Cert.decode_cert z.okc | throw (IO.userError "compact certificate")
    let some (pin,_) := decodeNativeOKP1 z.okp z.ticks | throw (IO.userError "graph")
    put (dir / "job.pin") pin
    put (dir / "left") cert.compact.1
    put (dir / "right") cert.compact.2
    for (fuel,accept) in [(z.ticks,true),(z.ticks-1,false)] do
      let out ← IO.Process.output {
        cmd := (← IO.FS.realPath cmd).toString, cwd := some dir,
        args := #["--compact","job.pin","left","right","--fuel",toString fuel]}
      require "compact graph budget" (if accept then
          out.exitCode == 0 && out.stdout.startsWith "CHECKED compact" && out.stdout.contains "residual 0"
        else out.exitCode == 1 && out.stderr.startsWith "REJECTED (compact proof graph)")
  let pin := dir / "statements.oks"
  let proof := dir / "evidence"
  put pin z.oks
  put (dir / "ref.bir") left.wire
  put (dir / "impl.bir") right.wire
  for (mode,wire) in [("--native-okp1",z.okp),("--native-okc1",z.okc)] do
    let args := [mode,pin.toString,proof.toString]
    put proof wire
    invoke exe (args ++ ["--expect-oath",scalar,"--fuel",toString z.ticks]) true
    invoke exe (args ++ ["--reference",(dir / "ref.bir").toString,(dir / "impl.bir").toString,
      "--reference-entry",entry,"--entry",entry,"--domain","0:255","--witness","4","--expect-oath",key]) true
    invoke exe (args ++ ["--expect-oath",views]) false
    invoke exe (args ++ ["--fuel",toString (z.ticks-1)]) false
    put proof (flip wire 10)
    invoke exe args false
  IO.println s!"packet_channels: exact pins, 256 inputs, both formats, {z.ticks} ticks, residual 0"

-- bind.Pack encodes text and byte vectors with minimal unsigned lengths.
private def part (bs : Bytes) : Bytes := Id.run do
  let mut n := bs.length
  let mut head := []
  for _ in [:10] do
    if n < 128 then return head.reverse ++ n.toUInt8 :: bs
    head := (128+n%128).toUInt8 :: head
    n := n/128
  return []

private def counterFile (exe : Option String) (dir : System.FilePath) (entry key point : String)
    (mode : List String) (wire raw bad : Bytes) : IO Unit := do
  let bir := dir / "input.bir"
  let ocv := dir / "evidence.ocv"
  let args := [ocv.toString,bir.toString,"--entry",entry,"--platform",linux,
    "--binding",key,"--point",point] ++ mode
  put bir wire
  for flag in ["--ocv","--native-ocv"] do
    put ocv raw
    invoke exe (flag :: args) true
    put ocv bad
    invoke exe (flag :: args) false

private def contract (exe : Option String) (dir : System.FilePath) : IO Unit := do
  let wire ← contractBir
  let raw ← ocv1
  let key := "814e567321a926eeb92bf29ba88f86202b2021cc549574a8c72bfb6bede74afb"
  let entry := "example:example.run_start"
  let some q := CLI.request wire entry linux key "[101]" ["--contract"] workCap |
    throw (IO.userError "contract request")
  let body := raw.take (raw.length-32)
  let bad := checksum (body.set 60 1)
  require "OCV1 attributed violation" (Counter.check q raw)
  require "OCV1 point-only violation" (Counter.check q (checksum (body.take 36 ++ [0,1,101])))
  require "OCV1 changed trap origin" ((Counter.decodeOCV1 bad).isSome && !Counter.check q bad)
  require "OCV1 changed binding" (!Counter.check q (checksum (flip body 4)))
  require "OCV1 normal return" (!Counter.check {q with inputs:=[.u64 100],domain:=fun _ => true}
    (checksum (body.take 36 ++ [0,1,100])))
  counterFile exe dir entry key "[101]" ["--contract"] wire raw bad
  IO.println "OCV1: run_start, input 101, ensures_violation, changed origin refused"

private def counter (exe : Option String) (dir : System.FilePath) (views : Bool) : IO Unit := do
  let wire ← if views then viewBir else packet
  let magic := if views then "OCV3" else "OCV2"
  let entry := "oath_input:example." ++ (if views then "mod_u32_at" else "packet_channels")
  let key := hex (sha wire)
  let point := if views then "[[9,20,7],1]" else "[4]"
  let expected := if views then 21 else 3
  let mode := [if views then "--views" else "--scalar",toString expected]
  let some q := CLI.request wire entry linux key point mode workCap | throw (IO.userError "point input")
  let query := Counter.query q (some expected)
  let z ← prove query.subject query.columns
  let some s := decodeNativeOKS1 z.oks | throw (IO.userError "point statement")
  let some claim := (Counter.role q.format).hash s | throw (IO.userError "point identity")
  -- The expected and observed words are independent of packet execution.
  let header := fun (observed : UInt8) =>
    if views then [0,0,21,observed,0,2,2,3,9,20,7,1,1]
    else [1,8,0,4,64,0,0,3,observed]
  let actual := if views then 20 else 2
  let frame := fun (hash : String) (body oks proof : Bytes) =>
    checksum (bytes magic ++ part (part (bytes hash) ++ part (bytes key) ++ body) ++ part oks ++ part proof)
  let raw := frame claim (header actual) z.oks z.okp
  let bad := frame claim (header (actual+2)) z.oks z.okp
  require s!"{magic} complete replay" (Counter.check {q with budget:=z.ticks} raw)
  require s!"{magic} changed observation" ((q.format.decode bad).isSome && !Counter.check q bad)
  require s!"{magic} false domain" (!Counter.check {q with domain:=fun _ => false} raw)
  require s!"{magic} different expected word" (!Counter.check {q with value:=fun _ => some (expected+1)} raw)
  require s!"{magic} point" (!Counter.check {q with inputs:=[]} raw)
  require s!"{magic} binding" (!Counter.check {q with binding:=claim} raw)
  require s!"{magic} platform" (!Counter.check {q with platform:=bytes "wasm32-unknown-unknown"} raw)
  require s!"{magic} one tick short" (!Counter.check {q with budget:=z.ticks-1} raw)
  require s!"{magic} claim" (!Counter.check q (frame key (header actual) z.oks z.okp))
  require s!"{magic} checksum" (!Counter.check q (flip raw (raw.length-1)))
  let alt ← prove query.subject (query.columns ++ [(true,true)])
  require s!"{magic} other statement" (!Counter.check q (frame claim (header actual) alt.oks alt.okp))
  require s!"{magic} other proof" (!Counter.check q (frame claim (header actual) z.oks alt.okp))
  let data := raw.take (raw.length-32)
  require s!"{magic} trailing field" ((q.format.decode (checksum (data ++ [0]))).isNone)
  require s!"{magic} non-minimal length" ((q.format.decode
    (checksum (data.take 5 ++ [129,0] ++ data.drop 6))).isNone)
  counterFile exe dir entry key point mode wire raw bad
  IO.println s!"{magic}: {entry} {point}, mismatch {expected} vs {actual}, {z.ticks} ticks"

private def emit (p : Ground.Pin) : IO Bytes := do
  if p.web then
    let some (out,_) := Oath.Wasm.LLVM.Fallback.emit p.key | throw (IO.userError "Wasm emission")
    return out.map Nat.toUInt8
  let some (out,_) := Oath.X64.LLVM.Fallback.emit p.key | throw (IO.userError "x64 emission")
  return out.toList

private def delivery (exe : Option String) (dir : System.FilePath) (selection : String)
    (p : Ground.Pin) (file : Bytes) (z : Pair) : IO Unit := do
  let pin := dir / "pin"
  let out := dir / "bundle"
  IO.FS.createDir pin
  IO.FS.createDir out
  let mode := if p.web then "--native-wasm" else "--native-x64"
  let image := out / (if p.web then "entry.wasm" else "entry.so")
  let args := [mode,pin.toString,out.toString] ++ (if p.route = .structural then ["--structural"] else [])
  put (pin / "selection") (bytes selection)
  put (pin / "entry.sha256") p.digest
  put (pin / "optimized.bir") p.bir
  put (pin / "statements.oks") p.statements
  put image file
  put (out / "proof.okp") z.okp
  invoke exe (args ++ ["--fuel",toString z.ticks]) true
  invoke exe (args ++ ["--fuel",toString (z.ticks-1)]) false
  put (out / "proof.okc") z.okc
  invoke exe args false
  IO.FS.removeFile (out / "proof.okp")
  invoke exe (args ++ ["--cached"]) true
  put image (flip file 0)
  invoke exe (args ++ ["--cached"]) false

private def target (exe : Option String) (web : Bool) (llvm : Option (Bytes × Bytes)) :
    IO Unit := IO.FS.withTempDir fun dir => do
  let symbol := if !web && llvm.isSome then "xorshift_next" else "run_start"
  let profile := if web then "wasm-ground-oks1" else "native-ground-oks1"
  let kind := if llvm.isSome then "bir33" else if web then "wasm" else "x64"
  let selection := s!"{profile}\n{kind}\n{symbol}\n"
  let bir ← match llvm with
    | none => library web
    | some (wire,_) => pure wire
  let base := if web then (llvm.map Prod.snd).getD [] else []
  let some initial := CLI.select web llvm.isNone selection bir [] [] base |
    throw (IO.userError s!"{profile}: selection")
  let file ← match llvm with
    | none => emit initial
    | some (_,out) => pure out
  let pinned := {initial with digest:=sha file}
  let z ← prove pinned.subject (Ground.columns pinned file)
  let p := {pinned with statements:=z.oks}
  let replay := if web then Ground.Wasm.replay else Ground.X64.replay
  let grant ← residual p.subject (p.job file).root
  for a in z.replays p.subject do
    require s!"{profile} publication" (replay p p a file)
    require "changed pin" (!replay p {p with symbol:=p.symbol ++ "x"} a file)
    require "wrong subject" (!replay p p {a with actual:={p.subject with linked:=[]}} file)
    require "short budget" (!replay p p {a with budget:=a.budget-1} file)
    require "different digest" (!replay p p a (flip file 0))
  for a in grant.replays p.subject do
    require "open root" (!replay p p {a with statement:=z.oks} file)
  -- Re-pin and re-prove the altered file. Acceptance by the entire
  -- native graph stage is necessary for this translation refusal test.
  let altered := flip file 0
  let different := {p with digest:=sha altered}
  let valid ← prove different.subject (Ground.columns different altered)
  let other := {different with statements:=valid.oks}
  for a in valid.replays other.subject do
    require "altered file has a closed graph" (Ground.authorize other other a altered)
    require "translation must still fail" (!replay other other a altered)
  delivery exe dir selection p file z
  IO.println s!"{profile}: {kind} {symbol}, {file.length} bytes, both formats, {z.ticks} ticks"

private def load (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).data.toList

def run (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  let (exe,rest) := match args with
    | "--cli" :: file :: more => (some file,more)
    | _ => (none,args)
  pins exe dir
  contract exe dir
  counter exe dir false
  counter exe dir true
  target exe true none
  target exe false none
  -- Optionally compare the LLVM builds of run_start and xorshift_next
  -- from e2ev/fixtures, with the inlined TLS reset for the shared object.
  match rest with
  | [] => pure ()
  | ["--llvm",wasmBir,wasm,x64Bir,elf] =>
    target exe true (some (← load wasmBir,← load wasm))
    target exe false (some (← load x64Bir,← load elf))
  | _ => throw (IO.userError "expected [--cli EXE] [--llvm WEB.bir FILE.wasm LINUX.bir FILE.so]")
  if exe.isSome then
    IO.println "Compiled Replay passed positive and negative controls for --native-okp1, \
      --native-okc1, --compact, --ocv, --native-ocv, --native-wasm and --native-x64."

end Checks.NativeReplayGate

def main (args : List String) : IO Unit := Checks.NativeReplayGate.run args
