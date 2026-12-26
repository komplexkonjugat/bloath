import Checks.Immutable
import Checks.Search
import Oath.BIR.Validate

/- Exercise the compiled consumer on the unmodified distribution. Retain
   the original validators, sparse pins and occurrence selections. Byte
   constants here refer only to these fixed independent v31 controls. -/
namespace Checks.Optimization
open Oath Oath.BIR

private def host := "x86_64-unknown-linux-gnu"
private def wasm := "wasm32-unknown-unknown"
private def bytes (s : String) := s.toList.map Char.toNat
private def read (dir : System.FilePath) (name : String) : IO (List Nat) := do
  return (← Oath.Frame.readFile (dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat

private def support (r : Runner) : IO Unit := do
  let flag : Declaration := ⟨"flag",[.con .bool],none⟩
  let same : Declaration := ⟨"seen",[.con .bool],some [.glob 0]⟩
  let roles := [(1,B)]
  for d in [same,{same with statement := [.glob 0,.con .bool],definition := some [.con .yes]},
                {same with definition := some [.glob 0,.con .yes]}] do
    let m := [flag,d]
    for v in [Prim.yes,Prim.no] do
      r.raw "opaque helper with two possible witnesses" true m [[.con v]]
    require "opaque alias, unused type or unused definition node"
      (!Public.ready m roles && (Pin.identities m roles).isNone)
  let m := [{flag with definition := some [.con .yes]},same]
  r.raw "transparent helper" true m []
  require "transparent support and independent mask"
    (Public.hull m roles == #[true,true] && Public.ready m roles &&
      (Pin.identities m roles).isSome && !Public.accepts m #[false,true] roles &&
      !Public.accepts m #[true,true,false] roles && !Public.ready m [(1,N)] &&
      !Public.ready m [(2,B)] && !Public.ready [same,flag] [(0,B)])
  -- The roles keep their slots. Reordering two equally typed imports
  -- with stale references still type checks, but changes the public hash.
  let bit := fun b => Segment.mk [] [{flag with definition := some [.con b]}] []
  let g := [bit .yes,bit .no,Segment.mk [0,1] [same] [],
            Segment.mk [0,1,2] [⟨"end",[.con .bool],some [.glob 2]⟩] []]
  let other := g.set 2 {g[2]! with deps := [1,0]}
  raw r "ordered helper imports" g true
  raw r "reordered helper imports" other true
  let id := fun graph => Pin.identities (Graph.statements graph) [(2,B)]
  require "changed global after relocation" ((id g).isSome && (id other).isSome && id g != id other)
  for text in ["{\"i\":1,\"i\":2}","{\"i\":1e8}","{\"i\":1.0}","{\"i\":-0}","[[[[]]]]"] do
    require "strict JSON" (!(Validate.manifestJson text).isOk)

private def wide : IO Unit := do
  let regs := List.replicate 128 Ty.unit ++ [.u8,.u64]
  let slots := List.replicate 128 Ty.unit ++ [.bytes 32]
  let layout : Wire.Layout := ⟨[.u8],regs,slots,.i64,1,false,1024⟩
  let index := [128,1,1,2,129,1,0,0]
  let site := [1,129,128,1]
  let src := [1,2,128,1,0] ++ index ++ site ++ [34,128,1] ++ index
  let store := [0] ++ site ++ [35] ++ index ++ [128,1]
  let check := fun (bs : List Nat) (edit : Opt.Edit) (offsets : List Nat) => do
    let l := {layout with frameEnd := 1000 + bs.length + 2}
    let some (i,[8,9]) := (Wire.located l).run (bs ++ [8,9]) | throw (IO.userError "wide read")
    let frame : Wire.Region := ⟨0,999,l.frameEnd,[[i]],none,0,0⟩
    let test := fun spans => Opt.validFields l.frameEnd frame {i with fields := spans} edit
      (List.replicate 1000 0 ++ bs ++ [8,9])
    require "wide registers, slots and origin" (i.first == 1000 && i.stop == 1000 + bs.length &&
      i.op == edit.instr false && i.fields.map (·.first) == offsets && test i.fields &&
      (Wire.operation l).run (bs ++ [8,9]) == some (i.op,[8,9]))
    let a :: _ := i.fields | throw (IO.userError "missing field")
    for bad in [[],[a,a],{a with first := 999,stop := 1000} :: i.fields.tail,
                {a with stop := a.stop+1} :: i.fields.tail,
                {a with role := .arithmetic} :: i.fields.tail] do
      require "invalid field selection" (!test bad)
  check src (.load 128 128 129 (some 16385)) [1012,1027]
  check store (.store 128 129 128 (some 16385)) [1013]
  for bad in [src.set 1 1,src.set 12 1,src.set 27 1,[1,2,128,129,0] ++ src.drop 4] do
    require "ownership shape, one-sided or nonminimal" ((Wire.located layout).run bad).isNone
  require "never propose inferred, IndexMax or shift"
    ((Opt.suggest (.memory (.load 2 0 1 .proved none))).isNone &&
     (Opt.suggest (.memory (.store 2 0 1 (.indexMax 4) none))).isNone &&
     (Opt.suggest (.binary 2 .u32 .shl false 0 1 none)).isNone &&
     !Opt.enabled .report (.binary 2 .i64 .div 0 1 none))

private def lower := "5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a"
private def upper := "ccdd741c5fe3bc8eb9502088804d674dee189f2bcc99dec465a17ef1e39d7577"
private def diff := "a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a"
private def full := "50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430"
private def small := "78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b"
private def double := "ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3"
private def one := "9dbd8df31c3c8fa9be3ad86f102c88fb0f3c0d31e90eebd1f4b32bc30a6ee107"

private def roles (dir : System.FilePath) : IO Unit := do
  let g ← graph dir "lower"
  let a ← read dir "lower"
  let m := Graph.statements g
  let some roles := ["Domain","Limit","Sorted","Lower"].mapM (Pin.occurrence g 3)
    | throw (IO.userError "search roles")
  let some c := Pin.selectView g roles [.view none,.u32] .u32 | throw (IO.userError "search pins")
  let spec := Public.viewRoles c
  let u := Public.hull m spec
  let sparse := {c with definitions := []}
  let stale := {c with definitions := [(c.reference,Z)]}
  let r := Search.request false false
  require "only add checked equations" (Public.viewReady g roles c && Pin.viewHash m c == some lower &&
    c.definitions.length == 4 && Public.marked u 319 && !(c.definitions.any (·.1 == 319)) &&
    sparse.validate r a g && (Public.enrich m u sparse).validate r a g &&
    !stale.validate r a g && !(Public.enrich m u stale).validate r a g &&
    !Public.accepts m (u.setIfInBounds 319 false) spec)
  let wrong := roles.set 3 ⟨3,5,"Upper"⟩
  let some alt := Pin.selectView g wrong c.params c.result | throw (IO.userError "upper occurrence")
  require "exact occurrence, telescope, precedence and multiplicity"
    (!Public.viewReady g wrong c && Pin.viewHash m alt == some upper && !alt.validate r a g &&
      !Public.viewReady g roles.reverse c && !Public.viewReady g roles.tail c &&
      !Public.viewReady g (roles.set 2 ⟨3,1,"Domain"⟩) c &&
      !Public.viewReady g (roles.set 0 ⟨2,1,"Domain"⟩) c &&
      !Public.viewReady g roles {c with params := c.params.reverse})
  let swap ← graph dir "lower_swap"
  require "reuse original ordered swap" (Public.viewReady swap roles sparse &&
    sparse.validateSwap r (Search.request false true) a (← read dir "lower_alt") swap)
  let t ← graph dir "trial-packed"
  require "ordered scalar occurrences" (Public.scalarReady t [⟨1,0,"D"⟩,⟨1,1,"pi"⟩] &&
    !Public.scalarReady t [⟨1,0,"D"⟩,⟨1,1,"S"⟩] && Pin.scalarHash (Graph.statements t) == some full)

private def edits (dir : System.FilePath) : IO Unit := do
  let a ← read dir "packed"
  let some parsed := annotated a | throw (IO.userError "packed")
  let some t := Validate.proposal parsed .report parsed.target a ⟨14,17⟩
    | throw (IO.userError "packed inner read")
  let b := t.bytes
  let r := t.request
  require "packed dual fields" (r.edit == .load 58 1 48 (some 65) &&
    t.fields == [⟨1954,1955,.ownership⟩,⟨1964,1965,.bounds⟩] &&
    b == (a.set 1954 1).set 1964 1 && Opt.validate r a b &&
    (Validate.proposal parsed .report parsed.target a ⟨14,19⟩).isNone)
  for wrong in [{r with definition := 1},{r with frame := 1},{r with site := ⟨7,13⟩},
      {r with target := bytes wasm},{r with profile := .library},{r with edit := .load 58 1 44 (some 65)},
      {r with edit := .load 58 1 48 (some 64)}] do
    require "wrong logical coordinate" (!Opt.validate wrong a b)
  let second := (b.set 1468 1).set 1478 1
  let platform := (b.set 6 121).set 38 121
  require "hidden edit and erased platform metadata" ((decode second).isSome && decode b == decode platform)
  for bad in [a,second,platform,b.dropLast,b ++ [0],b.set 30 2,b.set 1956 64,b.set 1954 0,b.set 1964 0] do
    require "exact original, both projections and one site" (!Opt.validate r a bad)
  let some changed := annotated b | throw (IO.userError "packed result")
  require "inferred load cannot be repeated" ((r.apply changed b).isNone)
  for n in [0,2,3,9,16,17,49,100] do
    let run := fun (p : Program) => runSteps p .frozen 0 10000 (start p (inputs n 0))
    require "packed machine" ((run parsed.image).isSome && run parsed.image == run changed.image)
  let a ← read dir "lower"
  let b := (a.set 811 1).set 821 1
  let r : Opt.Request := ⟨bytes host,.library,0,0,⟨3,6⟩,.view 12 0 11 (some 19)⟩
  require "view edit and complete closure" (Opt.validateView r a b && !Opt.validateView r a (b.set 946 27) &&
    !Opt.validateView {r with frame := 1} a b && !Opt.validateView r a (← read dir "lower_alt"))
  let p ← Views.image a
  let q ← Views.image b
  for xs in [[],[0],[1,1],[2,0,1],[3,2,1,0],List.range 128] do
    for key in [0,1,2,127,2^32-1] do
      let args := Search.input xs key
      let some (.normal n) := Views.outcome p args 1024 | throw (IO.userError "search")
      require "exact result even on unordered inputs" (Views.outcome q args 1024 == some (.normal n))
  let denied ← read dir "adjacent"
  let other := (denied.set 810 1).set 820 1
  require "denial blames the original saved caller" (Opt.validateView r denied other &&
    [← Views.image denied,← Views.image other].all fun image =>
      Views.outcome image (Search.input [1,1] 1) == some (.trap .requiresClause (some 13)))
  let some a := annotated (← read dir "bisect") | throw (IO.userError "bisect")
  let callee : Opt.Request := ⟨a.target,.report,1,1,⟨4,11⟩,.binary 15 .i64 .add 10 14 (some 12)⟩
  require "checked callee is not an entry site" ((callee.select a).isNone)

-- Construct a new header and a longer frame for these two fixtures. The
-- production reader must rediscover the offsets, including the helper
-- relocation, ABI plan and a platform with a different byte length.
private def library (src : List Nat) (region : Wire.Region) (symbol platform : String)
    (scalar : Bool) : List Nat :=
  let enc := fun n => (uint ByteArray.empty n).data.toList.map UInt8.toNat
  let text := fun s => enc (bytes s).length ++ bytes s
  let frame := (src.drop region.first).take (region.exportStart - region.first) ++
    [1] ++ text symbol ++ (src.drop region.exportStop).take (region.stop - region.exportStop)
  let header := src.take 5 ++ text platform ++ [2,0,0,0,0,0,2] ++ text symbol ++ text platform
  let tail := src.drop region.stop
  header ++ (src.drop 62).take (region.first-64) ++ enc frame.length ++ frame ++
    (if scalar then tail.dropLast ++ [1,0,0,0,0] else tail)

private def bindings (dir : System.FilePath) : IO Unit := do
  for (name,symbol,site,report) in [("lower","binary_search",Opt.Site.mk 3 6,false),
                                   ("packed","packed",⟨14,17⟩,true)] do
    let src ← read dir name
    let select := fun {α} (a : Wire.Annotated α) => do
      let f ← a.frames.head?
      let p ← Validate.proposal a (if report then .report else .library) (bytes host) src site
      pure (f,p)
    let some (f,p) := (if report then (annotated src).bind select else (Slice.annotated src).bind select)
      | throw (IO.userError "release proposal")
    for platform in [host,wasm] do
      let before := library src f symbol platform report
      let after := library p.bytes f symbol platform report
      let l : Validate.Link := ⟨platform,symbol,before,after⟩
      require s!"{name} release {platform}" (Validate.bound l p src &&
        (decode before).isNone && (Slice.decode before).isNone)
      for wrong in [{l with symbol := "other"},{l with platform := "other"},{l with original := src},
                  {l with candidate := p.bytes},{l with candidate := before},
                  {l with candidate := after.dropLast},{l with candidate := after ++ [0]},
                  {l with candidate := after.set (after.length-1) 1},
                  {l with original := before.set (before.length-8) 65},
                  {l with candidate := after.set (after.length-8) 65}] do
        require "wrong export, platform, helper name, framing or ABI" (!Validate.bound wrong p src)

private def positive (r : Runner) (dir : System.FilePath) (name manifest : String)
    (selection : Validate.Selection) (sites : List (Nat × Nat)) : IO Unit := do
  let g ← graph dir name
  let a ← read dir name
  let text ← IO.FS.readFile manifest
  let .ok none := Validate.inspect selection text g a none | throw (IO.userError s!"{name}: readout")
  let base := (dir / name).toString
  let args := #["--bir",base ++ ".ogs",base ++ ".ogp",base ++ ".bir",manifest,
    "--expect-claim",selection.hash,"--entry",selection.entry,"--platform",selection.platform,
    "--spec-module",toString selection.segment] ++
      (selection.leaf.map (fun k => #["--leaf",k])).getD #[]
  let run := fun (tail : Array String) (code : UInt32) (output : String) => do
    let some (cmd,_) := r.executables | return
    let result ← IO.Process.output {
      cmd,args := args ++ tail,inheritEnv := false,env := #[("PATH",some "/nonexistent")]}
    require s!"standalone {name} {tail}: {result.stderr}"
      (result.exitCode == code && (result.stdout ++ result.stderr).contains output)
  run #[] 0 "CHECKED BIR"
  for (block,pc) in sites do
    let .ok (some p) := Validate.inspect selection text g a (some (⟨block,pc⟩,none))
      | throw (IO.userError s!"{name}: failed 0.{block}.{pc}")
    require s!"{name}: real nonidentity" (p.bytes != a && p.bytes.length == a.length)
    let b := ByteArray.mk (p.bytes.map Nat.toUInt8).toArray
    let candidate := (r.dir / "candidate.bir").toString
    IO.FS.writeBinFile candidate b
    let suffix := #["--opt",s!"0.{block}.{pc}"]
    run (suffix.push candidate) 0 s!"candidate SHA-256 {Pin.hex (sha256 b)}"
    if name == "reduce" then
      run (suffix.push (base ++ ".bir")) 1 "candidate BIR"
      run #["--opt",s!"1.{block}.{pc}"] 2 "Usage:"

private def linked (r : Runner) : IO Unit := do
  let some (_,blood) := r.executables | return
  let name := "reduce"
  let path := "Checks/owned/reduce"
  let out ← IO.Process.output {cmd := blood, args := #["prove",path ++ ".blood","demo.reduce",
    "--frozen",path ++ ".oath","--expect-claim",one,"--proof",path ++ ".proof",
    "--budget","0","--emit-bir","--out",(r.dir / "reduce.ogp").toString]}
  require s!"reduce: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir name
  raw r name g true
  let selection : Validate.Selection := ⟨one,host,"oath_input:demo.reduce",none,1⟩
  positive r r.dir name (path ++ ".oath") selection [(0,2),(0,4)]
  let a ← read r.dir name
  let text ← IO.FS.readFile (path ++ ".oath")
  let inspect := fun s t m b => Validate.inspect s t m a (some (⟨0,2⟩,some b))
  let b := a.set 235 31
  require "consumer candidate" ((inspect selection text g b).isOk && !(inspect selection text g a).isOk)
  for bad in [{selection with hash := full},{selection with platform := wasm},{selection with segment := 0},
              {selection with entry := "other:demo.reduce"},{selection with leaf := some "demo.reduce"}] do
    require "wrong consumer selection" (!(inspect bad text g b).isOk)
  for (k,v) in [("[1]","[2]"),("demo.reduce","demo.nest"),("v4","v5"),("spec.proof","../spec.proof"),
                ("\"D\"","\"S\""),("i64","u64"),("{","{\"extra\":1,")] do
    require s!"wrong manifest {k}" (text.contains k && !(inspect selection (text.replace k v) g b).isOk)
  let i := g.length-1
  let bad := g.set i {g[i]! with proofs := g[i]!.proofs.set 0 [.con .zero]}
  require "check the original proof again" (!(inspect selection text bad b).isOk)

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  support r
  wide
  roles dir
  edits dir
  bindings dir
  for (name,pin,sites) in [("double",double,[(0,2)]),("repeated",double,[(3,7)]),
      ("bisect",double,[(0,5)]),("split",double,[]),("trial",full,[(5,2),(9,2)]),
      ("sieve",small,[(10,3)]),("packed",full,[(7,13),(14,17)])] do
    let folder := if pin == double then "frozen" else "primes"
    positive r dir name s!"../examples/{folder}/{name}.oath"
      ⟨pin,host,s!"oath_input:demo.{name}",none,1⟩ sites
  for (name,target,pin) in [("lower","binary_search",lower),("upper","upper_bound",upper)] do
    for (suffix,leaf) in [("","midpoint_u32"),("_alt","midpoint_alt")] do
      positive r dir (name ++ suffix) s!"../examples/slices/{name}{suffix}.oath"
        ⟨pin,host,s!"example:example.{target}{suffix}",some s!"example:example.{leaf}",3⟩ [(3,6),(6,2)]
  positive r dir "first_diff" "../examples/slices/first_diff.oath"
    ⟨diff,host,"example:example.first_diff",none,3⟩ [(10,3)]
  linked r
  IO.println "Checked public readout, single-site edits, later visits, caller blame and Library correspondence"

end Checks.Optimization
