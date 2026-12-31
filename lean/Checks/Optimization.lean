import Checks.Immutable
import Checks.Search
import Checks.ReleaseCases
import Oath.BIR.Validate

/- Exercise the compiled consumer on the unmodified distribution. Retain
   the original validators, sparse pins and occurrence selections. Byte
   constants here refer only to these fixed independent v33 controls. -/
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

-- Positions in the two copies of a place must survive multibyte slot,
-- register and origin ids. Give the reader an actual body span and tail.
open Generic in
private def wide : IO Unit := do
  let l : V31.Layout :=
    {types := [.number ⟨8,false⟩,.number ⟨64,false⟩,.array 0 32],
     slots := List.replicate 128 0 ++ [2],regs := List.replicate 128 0 ++ [0,1],frame := 0,stop := 0}
  let index := [128,1,1,2,129,1,0,0]
  let origin := [1,129,128,1]
  let src := [1,2,128,1,0] ++ index ++ origin ++ [34,128,1] ++ index
  let store := [0] ++ origin ++ [35] ++ index ++ [128,1]
  let parse : List Nat → Option Instruction := fun bs => do
    let bytes : List Nat := bs ++ [0,0,8,9]
    let (row,[8,9]) ← (V31.instruction {l with stop := 1000 + bytes.length} l.locals).run bytes | none
    return row.instruction
  let check := fun (bs : List Nat) (op : Generic.Check) (offsets : List Nat) => do
    let some i := parse bs | throw (IO.userError "wide read")
    let wire := List.replicate 1000 0 ++ bs ++ [0,0,8,9]
    let image : V31.Image := ⟨[],1,0,[⟨0,999,wire.length-2⟩],[(⟨0,0,0⟩,i)],none⟩
    let dst := offsets.foldl (fun b k => List.set b k op.tags.2) wire
    let test := fun spans => Batch.recover image wire dst ⟨⟨0,0,0⟩,0,op,some 16385,spans⟩
    require "wide registers, slots and origin" (i.first == 1000 && i.stop == 1000 + bs.length &&
      i.fields.map (·.first) == offsets && test i.fields)
    let a :: _ := i.fields | throw (IO.userError "missing field")
    for bad in [[],[a,a],{a with first := 999,stop := 1000} :: i.fields.tail,
                {a with stop := a.stop+1} :: i.fields.tail,
                {a with role := .arithmetic} :: i.fields.tail] do
      require "invalid field selection" (!test bad)
  check src (.load 128 128 129 ⟨8,.owned 32⟩) [1012,1027]
  check store (.store 128 129 128 ⟨8,.owned 32⟩) [1013]
  for bad in [src.set 1 1,src.set 12 1,src.set 27 1,[1,2,128,129,0] ++ src.drop 4] do
    require "no edit on malformed ownership, one-sided or nonminimal input"
      ((parse bad).all fun i => i.fields.isEmpty && (i.action matches .effect _))
  for op in [Generic.Arithmetic.div,.shl,.shr,.neg] do
    require "disabled operation" (!Validate.enabled .report (.arithmetic 2 ⟨64,true⟩ op 0 1))

private def lower := "5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a"
private def upper := "ccdd741c5fe3bc8eb9502088804d674dee189f2bcc99dec465a17ef1e39d7577"
private def diff := "a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a"
private def full := "50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430"
private def small := "78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b"
private def double := "ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3"
private def one := "9dbd8df31c3c8fa9be3ad86f102c88fb0f3c0d31e90eebd1f4b32bc30a6ee107"

private def standalone (cmd : String) (args : Array String) (ok : Bool) : IO String := do
  let out ← IO.Process.output {cmd,args,inheritEnv := false,env := #[("PATH",some "/nonexistent")]}
  require s!"standalone {args}: {out.stdout} {out.stderr}"
    (if ok then out.exitCode == 0 && out.stdout.startsWith "CHECKED BIR"
     else out.exitCode == 1 && out.stderr.startsWith "REJECTED (BIR)" && out.stdout.isEmpty)
  return out.stdout

private def replayChain (r : Runner) (cmd : String) (args : Array String) : IO Unit := do
  let (s,p) ← Oath.Frame.graphFiles args[1]! args[2]!
  let frames ← if args[0]! == "--contract" then do
      let (m,ps) ← IO.ofExcept (Oath.Frame.decode s p)
      pure fun arg => encode m (chainProof ps arg)
    else do
      let g ← IO.ofExcept (Oath.Frame.decodeGraph s p)
      pure (chainFrames g)
  let a := r.dir / "chain.statements"
  let b := r.dir / "chain.proof"
  checkChain cmd ((args.set! 1 a.toString).set! 2 b.toString) frames fun x y => do
    IO.FS.writeBinFile a x
    IO.FS.writeBinFile b y

private def selections (r : Runner) (dir : System.FilePath) : IO Unit := do
  let some (cmd,_) := r.executables | return
  let path := fun (name : String) => (dir / name).toString
  let file := r.dir / "contract.json"
  let spec := "{\"inputs\":[\"u32\",\"u32\"],\"result\":\"u32\",\"witness\":[0,1],\"wide\":0," ++
    "\"pre\":[[\"lt\",[\"input\",0],[\"input\",1]],\"true\"],\"post\":\"mean\"}"
  let contract := #["--contract",path "midpoint_u32.ocs",path "midpoint_u32.ocp",path "midpoint_u32.bir",
    file.toString,"--entry","example:example.midpoint_u32","--platform",host]
  IO.FS.writeFile file spec
  let _ ← standalone cmd contract true
  replayChain r cmd contract
  let empty ← IO.Process.output {
    cmd,args := contract ++ #["--fuel","0"],inheritEnv := false,env := #[("PATH",some "/nonexistent")]}
  require s!"contract fuel: {empty.stderr}" (empty.exitCode == 1 && empty.stdout.isEmpty &&
    empty.stderr.startsWith "REJECTED (BIR): category=fuel_exhausted " &&
    empty.stderr.contains " consumed=0 remaining=0 ")
  for (old,new) in [("[0,1]","[0,2]"),("lt","le"),("mean","any"),("u32","u64")] do
    IO.FS.writeFile file (spec.replace old new)
    let _ ← standalone cmd contract false
  let pair := #["--equiv",path "equiv.ogs",path "equiv.ogp",path "repeated.bir",path "double.bir",
    "../examples/oaths/repeated.oath","../examples/oaths/double.oath","--expect-oath",double,
    "--left-entry","oath_input:demo.repeated","--right-entry","oath_input:demo.double",
    "--platform",host,"--spec-module","1"]
  let swap := #["--swap",path "lower_swap.ogs",path "lower_swap.ogp",path "lower.bir",path "lower_alt.bir",
    "../examples/slices/lower.oath","../examples/slices/lower_alt.oath","--expect-oath",lower,
    "--left-entry","example:example.binary_search","--right-entry","example:example.binary_search_alt",
    "--platform",host,"--spec-module","3","--left-leaf","example:example.midpoint_u32",
    "--right-leaf","example:example.midpoint_alt"]
  for args in [pair,swap] do
    let _ ← standalone cmd args true
    replayChain r cmd args
    let views := args[0]! == "--swap"
    let _ ← standalone cmd (args.set! 0 (if views then "--equiv" else "--swap")) false
    -- Reverse the consumer's whole selection, keeping the checked graph.
    let rev := ((args.swapIfInBounds 3 4).swapIfInBounds 5 6).swapIfInBounds 10 12
    let _ ← standalone cmd (if views then rev.swapIfInBounds 18 20 else rev) false
  let altered := r.dir / "admission.oath"
  IO.FS.writeFile altered ((← IO.FS.readFile pair[6]!).replace "[5]" "[3]")
  let _ ← standalone cmd (pair.set! 6 altered.toString) false
  let _ ← standalone cmd (swap.set! 16 "1") false

private def ceilings (r : Runner) (dir : System.FilePath) : IO Unit := do
  let file := r.dir / "boundary.bir"
  let src ← read dir "double"
  let head := src.take (src.length - (bytes "oath_input:demo.double").length - 3)
  require "independent v33 wire ceilings"
    (Validate.compactLimit == 65536 && Generic.V31.maxWireBytes == 536870912)
  for size in [65535,65536,65537] do
    let n := size - head.length - 5
    let wire := head ++ (uint ByteArray.empty n).data.toList.map UInt8.toNat ++
      List.replicate n 120 ++ [0,0]
    let b := ByteArray.mk (wire.map Nat.toUInt8).toArray
    IO.FS.writeBinFile file b
    let accepted ← try
      pure ((← Frame.readFile file Validate.compactLimit) == b)
    catch _ => pure false
    require s!"complete BIR file of {size} bytes"
      (b.size == size && accepted == (size ≤ 65536) &&
       (← Frame.readFile file Generic.V31.maxWireBytes) == b &&
       (Generic.V31.decodeModule wire).isSome && (Generic.V31.decodeModule (wire ++ [0])).isNone)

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
  let parsed ← machine a
  let .ok (some t) := Validate.proposal ⟨parsed,false⟩ a [⟨0,14,17⟩] none
    | throw (IO.userError "packed inner read")
  let b := t.bytes
  let [r] := t.rows | throw (IO.userError "packed coordinates")
  require "packed dual fields" (r.check == .load 58 1 48 ⟨8,.owned 625000⟩ && r.origin == some 65 &&
    r.fields == [⟨1954,1955,.ownership⟩,⟨1964,1965,.bounds⟩] &&
    b == (a.set 1954 1).set 1964 1 && Generic.Batch.validate t.rows a b &&
    (Validate.request parsed ⟨0,14,19⟩).isNone)
  for wrong in [{r with site := ⟨1,14,17⟩},{r with frame := 1},{r with site := ⟨0,7,13⟩},
      {r with check := .load 58 1 44 ⟨8,.owned 625000⟩},{r with origin := some 64},
      {r with fields := r.fields.reverse},{r with fields := r.fields.drop 1}] do
    require "wrong logical coordinate" (!Generic.Batch.validate [wrong] a b)
  let second := (b.set 1468 1).set 1478 1
  let platform := (b.set 6 121).set 38 121
  require "hidden edit and platform metadata" ((Generic.V31.decode second).isSome &&
    (Generic.V31.decode platform).isSome)
  for bad in [a,second,platform,b.dropLast,b ++ [0],b.set 30 2,b.set 1956 64,b.set 1954 0,b.set 1964 0] do
    require "exact original, both projections and one site" (!Generic.Batch.validate t.rows a bad)
  let changed ← machine b
  require "inferred load cannot be repeated" ((Validate.request changed r.site).isNone)
  for n in [0,2,3,9,16,17,49,100] do
    let before := run parsed n 0 .frozen 10000
    require "packed machine" (before.isSome && before == run changed n 0 .frozen 10000)
  let a ← read dir "lower"
  let b := (a.set 811 1).set 821 1
  let some r := Validate.request (← machine a) ⟨0,3,6⟩ | throw (IO.userError "search row")
  require "view edit and complete closure" (Generic.Batch.validate [r] a b &&
    !Generic.Batch.validate [r] a (b.set 946 27) &&
    !Generic.Batch.validate [{r with frame := 1}] a b && !Generic.Batch.validate [r] a (← read dir "lower_alt"))
  let p ← Views.image a
  let q ← Views.image b
  for xs in [[],[0],[1,1],[2,0,1],[3,2,1,0],List.range 128] do
    for key in [0,1,2,127,2^32-1] do
      let args := Search.input xs key
      let some (.normal n) := Views.outcome p args 1024 | throw (IO.userError "search")
      require "exact result even on unordered inputs" (Views.outcome q args 1024 == some (.normal n))
  let denied ← read dir "adjacent"
  let other := (denied.set 810 1).set 820 1
  let some r := Validate.request (← machine denied) ⟨0,3,6⟩ | throw (IO.userError "denied row")
  require "denial blames the original saved caller" (Generic.Batch.validate [r] denied other &&
    [← Views.image denied,← Views.image other].all fun image =>
      Views.outcome image (Search.input [1,1] 1) == some (.trap .requiresClause (some 13)))
  let a ← machine (← read dir "bisect")
  require "checked callee is not an entry site" ((Validate.request a ⟨1,4,11⟩).isNone)

-- Construct a new header and an exported frame for these fixtures. The
-- production reader must rediscover the offsets, including the helper
-- relocation, ABI plan and a platform with a different byte length.
private def library (src : List Nat) (region : Generic.V31.FunctionFrame) (symbol platform : String)
    (scalar : Bool) : List Nat :=
  let enc := fun n => (uint ByteArray.empty n).data.toList.map UInt8.toNat
  let text := fun s => enc (bytes s).length ++ bytes s
  let frame := (src.drop region.range.first).take (region.fn.tail.exportStart - region.range.first) ++
    [1] ++ text symbol ++ (src.drop region.fn.tail.exportStop).take (region.range.stop - region.fn.tail.exportStop)
  let header := src.take 5 ++ text platform ++ [2,0,0,0,0,0,2] ++ text symbol ++ text platform
  let start := 62 + ((region.fn.tail.exportName.map fun s => s.length+1).getD 0)
  let tail := src.drop region.range.stop
  header ++ (src.drop start).take (region.range.first-start-2) ++ enc frame.length ++ frame ++
    (if scalar then tail.dropLast ++ [1,0,0,0,0] else tail)

private def bindings (dir : System.FilePath) : IO Unit := do
  let dst ← faultBytes "helper"
  let src := (dst.set 282 3).set 455 0
  for arch in [Opt.Release.Platform.web,.linux] do
    let (before,after) := ReleaseCases.images src dst arch
    require "per-target linked batch SHA-256"
      (decide (Opt.Release.measure Validate.measurement arch before after = ReleaseCases.pins arch))
  for (name,symbol,site,report) in [("lower","binary_search",Generic.Site.mk 0 3 6,false),
                                   ("packed","packed",⟨0,14,17⟩,true)] do
    let src ← read dir name
    let m ← machine src
    let f :: _ := m.frames | throw (IO.userError "release frame")
    let .ok (some p) := Validate.proposal ⟨m,true⟩ src [site] none
      | throw (IO.userError "release proposal")
    for platform in [host,wasm] do
      let before := library src f symbol platform report
      let after := library p.bytes f symbol platform report
      let l : Validate.Link := ⟨platform,symbol,before,after⟩
      require s!"{name} release {platform}" ((Validate.bound Validate.measurement l p src).isSome &&
         (Generic.V31.decodeModule before).any (·.abi == .library) && ((Generic.Immutable.decode before).isSome == !report))
      for wrong in [{l with symbol := "other"},{l with platform := "other"},{l with original := src},
                  {l with candidate := p.bytes},{l with candidate := before},
                  {l with candidate := after.dropLast},{l with candidate := after ++ [0]},
                  {l with candidate := after.set (after.length-1) 1},
                  {l with original := before.set (before.length-8) 65},
                  {l with candidate := after.set (after.length-8) 65}] do
        require "wrong export, platform, helper name, framing or ABI"
          ((Validate.bound Validate.measurement wrong p src).isNone)

-- Reconstruct each release link independently. Check the same digests as
-- the stock driver tests and try a stale edit and an incorrect target.
private def releasePair (r : Runner) (args : Array String) (p : Validate.Proposal) (a : List Nat)
    (f : Generic.V31.FunctionFrame) (symbol target old new : String)
    (changes : List (Nat × Nat) := []) : IO Unit := do
  let write := fun (name : String) (data : List Nat) => do
    let b := ByteArray.mk (data.map Nat.toUInt8).toArray
    let file := (r.dir / name).toString
    IO.FS.writeBinFile file b
    pure (file,Pin.hex (sha256 b))
  let (file,_) ← write "checked.bir" p.bytes
  let m ← machine a
  let emit := fun b => library b f symbol target (m.abi == .report)
  let before := emit a
  let after := emit p.bytes
  let (src,h) ← write "release.bir" before
  let (dst,k) ← write "optimized.bir" after
  let l : Validate.Link := ⟨target,symbol,before,after⟩
  require s!"independent {symbol} {target} release images"
    (p.coversExport && h == old && k == new && (Validate.bound Validate.measurement l p a).isSome)
  for (offset,value) in changes do
    let u := emit (a.set offset value)
    let v := emit (p.bytes.set offset value)
    require "a changed limit, denial or fallback is a different program" ((Generic.V31.decodeModule u).isSome &&
      (Generic.V31.decodeModule v).isSome &&
      (Validate.bound Validate.measurement {l with original := u, candidate := v} p a).isNone &&
      (Validate.bound Validate.measurement {l with candidate := v} p a).isNone)
  if let some (cmd,_) := r.executables then
    let run := fun (arch b : String) => IO.Process.output {
      cmd,inheritEnv := false,env := #[("PATH",some "/nonexistent")],
      args := args ++ #[file,"--release",arch,symbol,src,b]}
    let ok ← run target dst
    let stale ← run target src
    let wrong ← run (if target == wasm then host else wasm) dst
    require s!"standalone {symbol} {target}: {ok.stderr}" (ok.exitCode == 0 &&
      ok.stdout.contains s!"Library correspondence {target} {symbol} {h} {k}" &&
      ok.stdout.contains "(all represented inputs)" &&
      [stale,wrong].all fun out => out.exitCode == 1 && out.stderr.contains "release link correspondence")

-- The same linked bytes carry two different theorems. Only the total
-- graph covers unrestricted calls.
private def unrestricted (r : Runner) (dir : System.FilePath) : IO Unit := do
  let g ← graph dir "total"
  let a ← read dir "total"
  let entry := "example:example.binary_search"
  let leaf := "example:example.midpoint_u32"
  let check := fun s b => Validate.total host entry (some leaf) s a [⟨0,3,6⟩] b
  let .ok (some p) := check g none | throw (IO.userError "all-input search proof")
  let some parsed := Generic.V31.decodeModule a | throw (IO.userError "all-input search BIR")
  let f :: _ := parsed.frames | throw (IO.userError "missing search frame")
  require "all-input search: distinct authorization"
    (a == (← read dir "lower") && p.bytes == (a.set 811 1).set 821 1 &&
      !(check (← graph dir "lower") none).isOk && !(check g (some a)).isOk &&
      !(check g (some (a.set 811 1))).isOk &&
      !(Validate.total host entry none g a []).isOk &&
      !(Validate.total host entry (some leaf) g (← read dir "upper") []).isOk)
  let path := (dir / "total").toString
  let args := #["--total",path ++ ".ogs",path ++ ".ogp",path ++ ".bir","--entry",entry,
    "--platform",host,"--leaf",leaf,"--opt","0.3.6"]
  let exported ← read dir "export-search"
  let self ← graph dir "export-search"
  let some linked := Generic.V31.decodeModule exported | throw (IO.userError "exported search BIR")
  let frame :: _ := linked.frames | throw (IO.userError "exported search frame")
  let .ok (some automatic) := Validate.total host entry (some leaf) self exported [⟨0,3,6⟩]
    | throw (IO.userError "exported all-input proof")
  require "the checked search already carries its own export"
    (frame.fn.tail.exportName == some (bytes "binary_search") && automatic.bytes == (exported.set 825 1).set 835 1 &&
      (Generic.Immutable.decode (exported.set 38 99)).isNone &&
      (Generic.Immutable.decode (exported.set 1070 99)).isNone)
  let src := (dir / "export-search").toString
  let short := #["--total",src ++ ".ogs",src ++ ".ogp",src ++ ".bir","--entry",entry,
    "--platform",host,"--leaf",leaf,"--opt","0.3.6"]
  for (target,old,new) in [
      (host,"01f46d633eff1136c1fa1f5e7308f3f8207d1bdd1f551b6f66c26aacd4a42ffe",
            "65ba838ecd6ae32744d120cd1920ecad19f87ab66c5b643532c8f9a36c9a346b"),
      (wasm,"ff775608e60ae8f100857c23d4f245b1e22ad8b390a1c3a438668144fc031ae1",
            "ad0ece28558488a34977a31d701fe51536a0313770bc0fad15e51498c28ed5c3")] do
    releasePair r short automatic exported frame "binary_search" target old new
    releasePair r args p a f "binary_search" target old new
    if let some (cmd,_) := r.executables then
      let limited := (dir / "lower").toString
      let file := fun (name : String) => (r.dir / name).toString
      let out ← IO.Process.output {
        cmd, inheritEnv := false, env := #[("PATH",some "/nonexistent")],
        args := #["--bir",limited ++ ".ogs",limited ++ ".ogp",limited ++ ".bir",
          "../examples/slices/lower.oath","--expect-oath",lower,"--entry",entry,"--platform",host,
          "--spec-module","3","--leaf",leaf,"--opt","0.3.6",file "checked.bir",
          "--release",target,"binary_search",file "release.bir",file "optimized.bir"]}
      require "a lower-bound proof cannot replace the all-length proof"
        (out.exitCode == 1 && out.stderr.contains "uncovered export")

private def guarded (r : Runner) (dir : System.FilePath) : IO Unit := do
  let hash := "cf41551b1372925bf366a60aa5f76fd9daf0642292f6b295a571f2b153d7b63f"
  let ref := "oath_input:direct.guarded"
  let entry := "example:example.prime_count"
  let q : Reference.Request := ⟨bytes ref,bytes entry,.u32,.i64,⟨0,2^32-1⟩,9⟩
  let g ← graph dir "guarded-packed"
  let a ← read dir "guarded-packed"
  let b ← read dir "guarded-trial"
  let self ← graph dir "guarded-trial"
  let some parsed := Generic.V31.decodeModule a | throw (IO.userError "guarded BIR")
  let f :: _ := parsed.frames | throw (IO.userError "missing prime frame")
  require "all u32 inputs, including the guarded return"
    (b == (← read dir "guarded-packed.ref") && b == (← read dir "guarded-trial.ref") &&
     Validate.coversExport q parsed 512 && validateRecursiveReference q b a 512 g && validateRecursiveReference (Generic.Counter.self q) b b 512 self &&
     (Validate.direct hash host ref ref q.interval 9 self b b [⟨0,9,2⟩]).isOk &&
     !validateRecursiveReference q b a 512 self && !validateRecursiveReference q b (a.set 1191 129) 512 g && !validateRecursiveReference q b (a.set 1265 1) 512 g)
  for d in [⟨0,10000000⟩,⟨1,2^32-1⟩,⟨0,2^32-2⟩] do
    let other := {q with interval := d}
    require "uncovered unsigned export" (!Validate.coversExport other parsed 512 && !validateRecursiveReference other b a 512 g)
  let path := (dir / "guarded-packed").toString
  if let some (cmd,_) := r.executables then
    let write := fun (suffix : String) (data : List Nat) => do
      let file := r.dir / s!"batch-{suffix}.bir"
      IO.FS.writeBinFile file (ByteArray.mk (data.map Nat.toUInt8).toArray)
      pure file.toString
    let args := #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
      "--expect-oath",hash,"--reference-entry",ref,"--entry",entry,"--platform",host,
      "--domain","0:4294967295","--witness","9","--opt","0.11.13","--opt","0.18.17"]
    let single := (a.set 1713 1).set 1723 1
    let both := (single.set 2212 1).set 2222 1
    let dst ← write "checked" both
    let _ ← standalone cmd (args.push (← write "partial" single)) false
    let _ ← standalone cmd (args.set! 20 "0.11.13") false
    let _ ← standalone cmd (args.push (← write "trailing" (both ++ [0]))) false
    for platform in [host,wasm] do
      let link := fun data => library data f "prime_count" platform true
      let before ← write "before" (link a)
      let after ← write "after" (link both)
      let request := args ++ #[dst,"--release",platform,"prime_count",before,after]
      let out ← standalone cmd request true
      require "both sites and the complete release"
        (out.contains "O1 0.11.13" && out.contains "O1 0.18.17" &&
         out.contains s!"Library correspondence {platform} prime_count")
      let _ ← standalone cmd (request.pop.push (← write "stale" (link single))) false
  for (j,atByte,native,web) in [
      (Generic.Site.mk 0 11 13,1713,"2f9ddae04a3bb321ed2d3b807c99c1e0a3b7971b6731a9e6c3805ce7df8073fd",
       "672ca5984009a1de9ed778a6f70beadd2ccfc8b896e4c1d6b5afed25da97cb3e"),
      (⟨0,18,17⟩,2212,"45aa14a9504a95cab3c95da5cd39397b5e2f67e44537f31d2c939decce5abd50",
       "5a4ad013d9010cac46688511862ec525100284dbabbc96e2347bf1ddcfd09f07")] do
    let .ok (some p) := Validate.direct hash host ref entry q.interval 9 g b a [j]
      | throw (IO.userError "guarded comparison")
    require "one guarded load" (p.bytes == (a.set atByte 1).set (atByte+10) 1)
    let some z := Generic.V31.decodeModule p.bytes | throw (IO.userError "guarded edit")
    for x in [0,1,2,9,16,31,49,10000001,2^32-1] do
      let run := fun image => Checks.run image x 0 .frozen 10000
      let some (.normal v) := run parsed | throw (IO.userError "guarded result")
      require "guard and fallback" (run z == some (.normal v) && (x ≤ 10000000 || v == 0))
    let args := #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
      "--expect-oath",hash,"--reference-entry",ref,"--entry",entry,"--platform",host,
      "--domain","0:4294967295","--witness","9","--opt",s!"0.{j.block}.{j.pc}"]
    releasePair r args p a f "prime_count" host
      "a89023fa088c4cc1a8a746cd6a82c26558f5b915db4218c305fc9db2eb7328ad" native [(1191,129),(1265,1)]
    releasePair r args p a f "prime_count" wasm
      "435e1ac39b4354e24372fd065e5d09a971de503930c877440208c7169d121127" web [(1191,129),(1265,1)]

-- A restricted direct comparison covers all callers here because the
-- candidate itself denies every other word before either edited load.
private def requiresEntry (r : Runner) (dir : System.FilePath) : IO Unit := do
  let hash := "3a5cc25d8439c4da2da87cf6cd76056cbc633755e25e594c0d053cf16485b362"
  let ref := "oath_input:direct.prime_count_reference"
  let entry := "example:example.prime_count_efficient"
  let q : Reference.Request := ⟨bytes ref,bytes entry,.u32,.i64,⟨0,10000000⟩,0⟩
  let g ← graph dir "prime-count"
  let a ← read dir "prime-count"
  let b ← read dir "prime-reference"
  let self ← graph dir "prime-reference"
  let some reference := Generic.V31.decodeModule b | throw (IO.userError "prime-reference BIR")
  let some parsed := Generic.V31.decodeModule a | throw (IO.userError "prime-count BIR")
  let f :: _ := parsed.frames | throw (IO.userError "missing prime-count frame")
  require "both entry contracts and two different runs" (b == (← read dir "prime-count.ref") &&
    b == (← read dir "prime-reference.ref") && Validate.coversExport q parsed 512 &&
    validateRecursiveReference q b a 512 g && validateRecursiveReference (Generic.Counter.self q) b b 512 self && !validateRecursiveReference q b a 512 self &&
    !(Validate.direct hash host ref entry ⟨0,10000001⟩ 0 g b a []).isOk)
  for site in [Generic.Site.mk 0 6 2,⟨0,12,3⟩] do
    require "reference multiplication" (Validate.direct hash host ref ref q.interval 0 self b b
      [site]).isOk
  for (i,v) in [(1151,129),(2466,5)] do
    let some wrong := Generic.V31.decodeModule (a.set i v) | throw (IO.userError "invalid entry mutation")
    require "wrong interval or wrong trap" (!Validate.coversExport q wrong 512)
  let path := (dir / "prime-count").toString
  for (j,atByte,native,web) in [
      (Generic.Site.mk 0 8 13,1616,"b9ab67547a30c702dd12225e3de72b8de8837078dc9a00c058b4ef4b3cd795ee",
       "e33c4ea9167228c4c96de3aaa55922cc63a1e20d3d0a4590de564e9641ca5043"),
      (⟨0,15,17⟩,2115,"a4d7ba6edcd67571def97bc1ff038592cc7e944309801e9ca6b927f29faab8ca",
       "436ce9958db9de0204a03e26c6e2b38d19f093c67b62da4d28945ebe42109c61")] do
    let .ok (some p) := Validate.direct hash host ref entry q.interval 0 g b a [j]
      | throw (IO.userError "prime comparison")
    require "one load, exact caller origin" (p.bytes == (a.set atByte 1).set (atByte+10) 1 &&
      !Generic.Batch.validate p.rows a (p.bytes.set 2468 1))
    let some z := Generic.V31.decodeModule p.bytes | throw (IO.userError "prime edit")
    for x in [0,1,2,9,16,31,49,10000001,2^31,2^32-1] do
      let run := fun image => Checks.run image x 0 .frozen 10000
      let some result := run parsed | throw (IO.userError "prime execution")
      require "same answer or entry trap" (run z == some result &&
        if x > 10000000 then result == .trap .requiresClause (some 0)
        else run reference == some result)
    let args := #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
      "--expect-oath",hash,"--reference-entry",ref,"--entry",entry,"--platform",host,
      "--domain","0:10000000","--witness","0","--opt",s!"0.{j.block}.{j.pc}"]
    let mutations := [(1151,129),(2466,5),(2468,1)]
    releasePair r args p a f "prime_count_efficient" host
      "36d76395d4b7d13947649f6c5a9e1fcd4e92701051c7440fec3c9d9591de07b9" native mutations
    releasePair r args p a f "prime_count_efficient" wasm
      "721d0fbe88c02bf413ff020ce48cf7e54b3507054f06e8fe7079c569b346062c" web mutations

-- The original traps at zero, outside 1..9. An exact release link and
-- a valid in-domain rewrite still cannot justify an unconditional export.
private def limited (r : Runner) : IO Unit := do
  let some (cmd,blood) := r.executables | return
  let ref := "oath_input:direct.limited"
  let entry := "example:example.apply"
  let hash := "ac9157dbb6528ff5732368744fc4f379fa595394e3f3b8c553533b989aea4976"
  let path := (r.dir / "limited").toString
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/direct/remainder","example.apply",
    "--reference","Checks/direct/limited.blood","--expect-oath",hash,"--witness","7","--proof",
    "Checks/direct/remainder.proof","--out",path ++ ".ogp","--emit-bir","--budget","0"]}
  require s!"limited remainder: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "limited"
  let a ← read r.dir "limited"
  let b ← read r.dir "limited.ref"
  let .ok (some p) := Validate.direct hash host ref entry ⟨1,9⟩ 7 g b a [⟨0,2,3⟩]
    | throw (IO.userError "limited comparison")
  let some parsed := Generic.V31.decodeModule a | throw (IO.userError "limited BIR")
  let f :: _ := parsed.frames | throw (IO.userError "limited frame")
  let some z := Generic.V31.decodeModule p.bytes | throw (IO.userError "limited edit")
  let run := fun image x => Checks.run image x 0 .frozen 64
  require "uncovered zero reaches the inferred remainder" (!p.coversExport && p.bytes == a.set 409 31 &&
    run parsed 0 == some (.trap .divisionByZero (some 6)) && run z 0 == some (.proofGap (some 6)) &&
    (List.range 9).all fun i => run z (i+1) == some (.normal (7 % (i+1))))
  let emit := fun u => library u f "remainder" wasm true
  let l : Validate.Link := ⟨wasm,"remainder",emit a,emit p.bytes⟩
  require "both restricted links correspond" ((Validate.bound Validate.measurement l p a).isSome)
  let write := fun (name : String) (data : List Nat) => do
    let file := path ++ name
    IO.FS.writeBinFile file (ByteArray.mk (data.map Nat.toUInt8).toArray)
    pure file
  let args := #["--direct",path ++ ".ogs",path ++ ".ogp",path ++ ".ref.bir",path ++ ".bir",
    "--expect-oath",hash,"--reference-entry",ref,"--entry",entry,"--platform",host,
    "--domain","1:9","--witness","7","--opt","0.2.3",← write ".candidate" p.bytes]
  let check := fun (tail : Array String) => IO.Process.output {
    cmd,inheritEnv := false,env := #[("PATH",some "/nonexistent")],args := args ++ tail}
  let ok ← check #[]
  let denied ← check #["--release",wasm,"remainder",← write ".before" l.original,← write ".after" l.candidate]
  require "limited proof may authorize O1 only" (ok.exitCode == 0 && ok.stdout.contains "O1 0.2.3" &&
    denied.exitCode == 1 && denied.stderr.contains "uncovered export")

private def positive (r : Runner) (dir : System.FilePath) (name manifest : String)
    (selection : Validate.Selection) (sites : List (Nat × Nat)) : IO Unit := do
  let g ← graph dir name
  let a ← read dir name
  let text ← IO.FS.readFile manifest
  let .ok none := Validate.inspect selection text g a [] | throw (IO.userError s!"{name}: readout")
  let base := (dir / name).toString
  let args := #["--bir",base ++ ".ogs",base ++ ".ogp",base ++ ".bir",manifest,
    "--expect-oath",selection.hash,"--entry",selection.entry,"--platform",selection.platform,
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
    let .ok (some p) := Validate.inspect selection text g a [⟨0,block,pc⟩]
      | throw (IO.userError s!"{name}: failed 0.{block}.{pc}")
    require s!"{name}: real nonidentity" (!p.coversExport && p.bytes != a && p.bytes.length == a.length)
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
  -- The recursive frame computes its midpoint through a linked helper
  -- before either self call. Reuse the original proof and public roles.
  let base := "../examples/oaths/bisect"
  let bisection ← IO.Process.output {cmd := blood, args := #["prove","Checks/linked_calls.blood","demo.bisect",
    "--oath",base ++ ".oath","--expect-oath",double,"--proof",base ++ ".proof",
    "--budget","0","--emit-bir","--out",(r.dir / "linked_bisect.ogp").toString]}
  require s!"linked bisect: {bisection.stdout} {bisection.stderr}"
    (bisection.exitCode == 0 && bisection.stdout.startsWith "PROVED")
  positive r r.dir "linked_bisect" (base ++ ".oath") ⟨double,host,"oath_input:demo.bisect",none,1⟩ []
  let name := "reduce"
  let path := "Checks/owned/reduce"
  let out ← IO.Process.output {cmd := blood, args := #["prove",path ++ ".blood","demo.reduce",
    "--oath",path ++ ".oath","--expect-oath",one,"--proof",path ++ ".proof",
    "--budget","0","--emit-bir","--out",(r.dir / "reduce.ogp").toString]}
  require s!"reduce: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir name
  raw r name g true
  let selection : Validate.Selection := ⟨one,host,"oath_input:demo.reduce",none,1⟩
  positive r r.dir name (path ++ ".oath") selection [(0,2),(0,4)]
  let a ← read r.dir name
  let text ← IO.FS.readFile (path ++ ".oath")
  let inspect := fun s t m b => Validate.inspect s t m a [⟨0,0,2⟩] (some b)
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
  ceilings r dir
  selections r dir
  support r
  wide
  roles dir
  edits dir
  bindings dir
  unrestricted r dir
  guarded r dir
  requiresEntry r dir
  limited r
  for (name,pin,sites) in [("double",double,[(0,2)]),("repeated",double,[(3,7)]),
      ("bisect",double,[(0,5)]),("split",double,[]),("trial",full,[(5,2),(9,2)]),
      ("sieve",small,[(10,3)]),("packed",full,[(7,13),(14,17)])] do
    let folder := if pin == double then "oaths" else "primes"
    positive r dir name s!"../examples/{folder}/{name}.oath"
      ⟨pin,host,s!"oath_input:demo.{name}",none,1⟩ sites
  for (name,target,pin) in [("lower","binary_search",lower),("upper","upper_bound",upper)] do
    for (suffix,leaf) in [("","midpoint_u32"),("_alt","midpoint_alt")] do
      positive r dir (name ++ suffix) s!"../examples/slices/{name}{suffix}.oath"
        ⟨pin,host,s!"example:example.{target}{suffix}",some s!"example:example.{leaf}",3⟩ [(3,6),(6,2)]
  positive r dir "first_diff" "../examples/slices/first_diff.oath"
    ⟨diff,host,"example:example.first_diff",none,3⟩ [(10,3)]
  linked r
  IO.println "Checked contracts, ordered comparisons, batch edits, caller blame and Library correspondence"

end Checks.Optimization
