import Oath.BIR.Counter
import Checks.Graph

/- The consumer chooses the point and the expected failure independently.
   Read the OCV2/OCV3 envelope, compare the typed header, replay its raw graph
   and validate the pointwise statements against the actual linked BIR.
   Source/image identity is checked by Blood on linked replay. -/
namespace Checks.Counter
open Oath Oath.BIR Oath.BIR.Generic.Immutable

export Oath.BIR.Generic.OCV (decode scalar)

private def host := "x86_64-unknown-linux-gnu"
private def checksummed (b : ByteArray) := b ++ sha256 b

-- The linked fixture computes x + x. Both 2^62 and 2^62+1 overflow;
-- selecting the former must still rule out a record naming the latter.
def contractTests (wire : List Nat) : IO Unit := do
  let subject := ByteArray.mk (Array.replicate 32 7)
  let q : Generic.OCV.Request := ⟨"oath_input:demo.double",host,Pin.hex subject,[.u64 (2^62)],.contract,16⟩
  let head := "OCV1".toUTF8 ++ subject
  let args := fun tag n => uint ((head.push tag).push 1) n
  let data := args 1 (2^62) ++ ByteArray.mk #[1,16] ++ "integer_overflow".toUTF8 ++ ByteArray.mk #[0,1,0]
  let good := checksummed data
  let check := fun b => (Generic.OCV.verify q wire b).isSome
  require "OCV1: linked overflow, attributed and original point-only form"
    (check good && check (checksummed (args 0 (2^62))) && !check (checksummed (args 0 0)) &&
      (Generic.OCV.verify {q with steps := 0} wire good).isNone &&
      (Generic.OCV.verify {q with inputs := [.u64 (2^62+1)]} wire good).isNone)
  for bad in [data.set! 4 0,data.set! 38 129,data.set! (data.size-3) 1,
              data.set! (data.size-1) 1,data.push 0,data.extract 0 (data.size-1)] do
    require "OCV1: repaired binding, coordinate, function, origin or framing" (!check (checksummed bad))
  require "OCV1: checksum" (!check (good.set! data.size (good[data.size]! ^^^ 1)))

-- The local CLI fixtures already have an independent oath hash and
-- coordinate. Reuse Blood's image-specific binding only for this fixture.
private def standalone (r : Runner) (name claim : String) (record : ByteArray)
    (entry point manifest : String) (segment : Nat) (leaf : Option String := none) : IO Unit := do
  let some (cmd,_) := r.executables | return
  let some h := Generic.OCV.read record | throw (IO.userError s!"{name}: invalid record")
  let args := #["--ocv",(r.dir / s!"{name}.ocv").toString,(r.dir / s!"{name}.bir").toString,
    "--entry",entry,"--platform",host,"--binding",h.binding,"--point",point,
    "--oath",manifest,"--expect-oath",claim,"--spec-module",toString segment] ++
    (match leaf with | some f => #["--leaf",f] | none => #[])
  let test := fun argv expected => do
    let out ← IO.Process.output {cmd,args := argv,inheritEnv := false,env := #[("PATH",some "/nonexistent")]}
    require s!"{name}: standalone {out.stdout} {out.stderr}" (out.exitCode == expected &&
      (if expected == 0 then out.stdout.startsWith "CHECKED BIR counterexample" else
        out.stderr.startsWith "REJECTED (BIR)"))
  test args 0
  test (args.set! 8 claim) 1
  let data := record.extract 0 (record.size-32)
  let some (n,j) := Frame.uintAt data 4 16384 | throw (IO.userError "missing header")
  -- Preserve the typed point and both bindings. Recompute the outer
  -- checksum even when deliberately damaging the inner proof frame.
  let path := r.dir / "changed.ocv"
  let put := fun (out value : ByteArray) => uint out value.size ++ value
  checkChain cmd (args.set! 1 path.toString) (chainFrames h.graph) fun s p =>
    IO.FS.writeBinFile path (checksummed (put (put (data.extract 0 (j+n)) s) p))
  -- The local scalar fixtures end their header with an observed value
  -- or origin. The view fixtures end it with the point; edit the header's
  -- call and failed clause separately for the nested requirement.
  let edits := if name == "denied" then [j+n-11,j+n-9,j+n-7,j+n-5]
    else if name == "mismatch" then [j+132,j+133,j+n-1] else [j+n-1]
  for i in edits do
    IO.FS.writeBinFile path (checksummed (data.set! i (data[i]! ^^^ 1)))
    test (args.set! 1 path.toString) 1

def checkScalar (r : Runner) (dir : System.FilePath) (name claim : String) (spec : Generic.Scalar.Bounded)
    (x : Nat) (observed : Failure) (steps : Nat) : IO (List Nat × Graph) := do
  let record ← Frame.readFile (dir / s!"{name}.ocv") Frame.maxGraphBytes
  let bytes := (← Frame.readFile (dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat
  let some g := scalar record claim x observed | throw (IO.userError s!"{name}: invalid OCV2 envelope")
  if dir == r.dir then
    let path := if name == "shift" then "Checks/words/count.oath" else "Checks/owned/cells.oath"
    standalone r name claim record (String.ofList (spec.name.map Char.ofNat)) s!"[{x}]" path 1
  raw r s!"{name}: pointwise proof" g true
  let other := match observed with
    | .mismatch want got => Failure.mismatch want (got+1)
    | .trap k i => .trap k (some (i.getD 0 + 1))
  require s!"{name}: OCV2 policy" ((scalar record "" x observed).isNone &&
    (scalar record claim (x+1) observed).isNone && (scalar record claim x other).isNone)
  let data := record.extract 0 (record.size-32)
  let some (_,j) := Frame.uintAt data 4 1024 | throw (IO.userError "missing header")
  -- Recompute the checksum after changing arity, argument type or format.
  for bad in [data.set! 3 51,data.set! (j+130) 0,data.set! (j+131) 32,data.set! (j+132) 0,
              data.push 0,data.extract 0 (data.size-1)] do
    require s!"{name}: malformed OCV2" ((scalar (bad ++ sha256 bad) claim x observed).isNone)
  let c := spec
  let selected := Generic.Specification.counterexample (.mathematical c x observed)
  let point : Generic.Selection := {purpose := .point,arguments := .signed x}
  let link : Generic.Application := {wire := bytes,budget := 256,steps}
  require s!"{name}: v33 mathematical counterexample"
    (Pin.verify selected point claim link g &&
      !Pin.verify selected {point with arguments := .signed (x+1)} claim link g &&
      !Pin.verify selected point claim {link with steps := 0} g)
  require s!"{name}: independent pointwise validation"
    (spec.counter x observed bytes g steps && !spec.verify bytes g &&
      !spec.counter x observed bytes g 0 && !spec.counter x other bytes g steps &&
      !spec.counter (x+1) observed bytes g steps &&
      !({spec with name := []} : Generic.Scalar.Bounded).counter x observed bytes g steps)
  let i := g.length-1
  for j in [:g[i]!.proofs.length] do
    let bad := g.set i {g[i]! with proofs := g[i]!.proofs.set j [.con .zero]}
    raw r s!"{name}: damaged point proof {j}" bad false
  return (bytes,g)

def check (r : Runner) (dir : System.FilePath) (name claim : String) (spec : Spec)
    (point : Request) (observed : Failure) (clause : Option (Nat × Origin) := none)
    (fuel : Option Nat := none) :
    IO (List Nat × Graph) := do
  let record ← Frame.readFile (dir / s!"{name}.ocv") Frame.maxGraphBytes
  let bytes := (← Frame.readFile (dir / s!"{name}.bir") 65536).data.toList.map UInt8.toNat
  let some g := decode record claim spec.result point.witness observed clause
    | throw (IO.userError s!"{name}: invalid OCV3 envelope")
  if dir == r.dir then
    let target := if name == "empty" then "read" else "call"
    standalone r name claim record s!"oath_input:probe.{target}" (if name == "empty" then "[[]]" else "[[0]]")
      s!"Checks/views/{target}.oath" 3 (point.leaf.map fun s => String.ofList (s.map Char.ofNat))
  raw r s!"{name}: pointwise proof" g true
  if let some cost := fuel then
    let s := r.dir / "point.ogs"
    let p := r.dir / "point.ogp"
    let frames := encodeGraph g
    IO.FS.writeBinFile s frames.1
    IO.FS.writeBinFile p frames.2
    graphFuel r name g cost s p
  let selected := Generic.Specification.counterexample (.immutable spec point observed)
  let request : Generic.Selection := {purpose := .viewPoint,arguments := .views point.witness}
  let link : Generic.Application := {wire := bytes,budget := 128,steps := 1024}
  require s!"{name}: v33 immutable counterexample"
    (Pin.verify selected request claim link g && !Pin.verify selected request claim {link with steps := 0} g)
  let other := match observed with
    | .mismatch want got => Failure.mismatch (want+1) got
    | .trap k i => .trap k (some (i.getD 0 + 1))
  let accept := fun b => (decode b claim spec.result point.witness observed clause).isSome
  let data := record.extract 0 (record.size-32)
  let repair := fun b => b ++ sha256 b
  let some (_,j) := Frame.uintAt data 4 16384 | throw (IO.userError "missing header")
  let wrongType := data.set! (j+130) (data[j+130]! ^^^ 1)
  require s!"{name}: OCV3 header" ((decode record claim spec.result point.witness other clause).isNone &&
    (decode record claim spec.result [] observed clause).isNone &&
    (decode record "" spec.result point.witness observed clause).isNone &&
    (decode record claim spec.result point.witness observed (some (99,none))).isNone)
  for bad in [record.extract 0 (record.size-1),record.set! data.size (record[data.size]! ^^^ 1),
              repair (data.push 0),repair (data.set! 3 50),repair wrongType,
              repair (data.set! 4 0),repair (data.extract 0 (data.size-1))] do
    require s!"{name}: OCV3 malformed or corrupted" (!accept bad)
  require s!"{name}: independent counterexample"
    (spec.validateCounter point observed bytes g 1024 && !spec.validate point bytes g &&
      !spec.validateCounter point observed bytes g 0 && !spec.validateCounter point other bytes g 1024 &&
      !spec.validateCounter {point with name := []} observed bytes g 1024)
  let last := g.length-1
  let root := g[last]!
  for j in [:root.proofs.length] do
    let bad := g.set last {root with proofs := root.proofs.set j [.con .zero]}
    raw r s!"{name}: damaged point proof {j}" bad false
  return (bytes,g)

end Checks.Counter
