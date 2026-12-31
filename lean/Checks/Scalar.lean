import Checks.LoopCertificates
import Checks.Graph
import Oath.BIR.Validate

/- Exercise the same linked image with the canonical symbolic reader
   and the independent packet observer. -/
namespace Checks
open Oath Oath.BIR

def machine (bytes : List Nat) : IO Generic.V31.Module := do
  let some p := Generic.V31.decodeModule bytes | throw (IO.userError "expected a valid BIR envelope")
  return p

def run (p : Generic.V31.Module) (x y : Nat) (m := Mode.contract) (steps := 128) :=
  Generic.Immutable.runSteps p.image.code steps (Scalars.start p.entry [x,y] m)

def supported (bytes : List Nat) :=
  (Generic.V31.decodeModule bytes).any fun p =>
    Validate.plainEntry p && p.names.any fun (id,name) =>
      id == p.entry && (Generic.Recursion.Side.select p name 256).isSome

def envelope (dir : System.FilePath) (name : String) (blocks : Nat) : IO (List Nat) := do
  let raw ← Oath.Frame.readFile (dir / s!"{name}.bir") 65536
  let bytes := raw.data.toList.map UInt8.toNat
  let p ← machine bytes
  require name (p.frames.head?.any (·.fn.blocks.length == blocks))
  for i in [:bytes.length] do
    require s!"{name}: prefix {i}" (Generic.V31.decodeModule (bytes.take i)).isNone
  let padded := bytes.take 5 ++ [128+bytes[5]!,0] ++ bytes.drop 6
  for bad in [bytes.set 0 0, bytes.set 3 2, bytes.set 4 30, bytes.set 4 31, bytes.set 4 32, bytes.set 4 34,
              bytes.set 6 256, padded, bytes ++ [0], List.replicate 65537 0] do
    require s!"{name}: malformed v33 framing" (Generic.V31.decodeModule bad).isNone
  return bytes

-- Locate the packed frame after the variable-length target and reference
-- hashes. Mutation offsets below are local to the pinned v33 test functions.
def frameStart (bytes : List Nat) (regs : Nat) : IO Nat := do
  let indices := bytes.zipIdx.filterMap fun (b,i) =>
    if b == 178 && (bytes.drop (i+1)).take 2 == [1,regs] then some i else none
  let [i] := indices | throw (IO.userError "expected a single packed function")
  return i

def malformed (bytes : List Nat) (start : Nat)
    (edits : List (String × Nat × Nat)) : IO Unit := do
  for (label,i,v) in edits do
    require label (!supported (bytes.set (start+i) v))


def frozenDisagreement (label : String) (bytes : List Nat) (c : Generic.Scalar.Bounded)
    (g : Graph) (x steps : Nat) (actual : Outcome) : IO Unit := do
  let p ← machine bytes
  let some l := Generic.Recursion.Side.signatureAt p c.name | throw (IO.userError label)
  require s!"{label}: refused roots and exact machine observation"
    (!c.verify bytes g && Generic.Counter.observe p l (Generic.Scalar.Bounded.inputs x) .frozen steps == some actual)

open Certificates
private def doubleTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "double" 1
  require "double: kernel fixture matches release" (bytes == (← faultBytes "double"))
  let f ← frameStart bytes 3
  malformed bytes f [
    ("packed tag",0,177), ("missing counted ownership",1,0), ("RC flag",3,1),
    ("bad RLE length",15,5), ("uninitialized argument",15,0), ("function def",29,1),
    ("parameter slot",44,1), ("parameter type",45,2), ("return type",47,0),
    ("slot index",49,1), ("register type",64,2), ("block id",68,1),
    ("ownership tag",74,1), ("ownership destination",75,2), ("slot index in load",83,1),
    ("origin option",102,2), ("unsupported instruction",104,255), ("duplicate def",105,1),
    ("destination out of range",105,3), ("wrong operand type",106,0),
    ("wrapping",107,5), ("unsupported binary instruction",107,255),
    ("undefined register",108,2), ("operand out of range",109,3),
    ("unknown terminator",112,255), ("return register",113,3),
    ("unknown fork role",127,0), ("fork sink",127,4),
    ("wrong return effect",149,1), ("wrong edge count",150,2), ("bad name index",154,1)]
  require "unsupported scalar type" (!supported (bytes.set (f-13) 6))
  require "short frame" (Generic.V31.decodeModule (bytes.set (f-2) 151)).isNone
  let longer := (bytes.take (f+152) ++ [0] ++ bytes.drop (f+152)).set (f-2) 153
  require "trailing byte inside packed frame" (Generic.V31.decodeModule longer).isNone
  let p ← machine bytes
  let inferred := bytes.set (f+107) 27
  let q ← machine inferred
  let sub ← machine (bytes.set (f+107) 1)
  require "signed difference" (run sub (2^63-1) 0 .frozen == some (.normal 0) &&
    supported (bytes.set (f+107) 1))
  for n in [0,5,1000000,2^62-1] do
    require "signed addition" (run p n 0 .frozen == some (.normal (n+n)))
  require "checked overflow" (run p (2^62) 0 .frozen == some (.trap .overflow (some 0)))
  require "violated inferred fact" (run q (2^62) 0 .frozen == some (.proofGap (some 0)))
  let square ← machine (bytes.set (f+107) 2)
  let inferredSquare ← machine (bytes.set (f+107) 29)
  for n in [0,1,5,3037000499] do
    require "signed product" (run square n 0 .frozen == some (.normal (n*n)) &&
      run inferredSquare n 0 .frozen == some (.normal (n*n)))
  for n in [3037000500,2^32] do
    require "checked product overflow vs violated NoWrap"
      (run square n 0 .frozen == some (.trap .overflow (some 0)) &&
       run inferredSquare n 0 .frozen == some (.proofGap (some 0)))
  for code in [3,4,30,31] do
    let byInput ← machine (bytes.set (f+107) code)
    let div := code == 3 || code == 30
    require "division and remainder" (
      run byInput 5 0 .frozen == some (.normal (if div then 1 else 0)) &&
      run byInput 0 0 .frozen == some (if code < 27 then .trap .divisionByZero (some 0)
        else .proofGap (some 0)))
  let (s,e) ← Oath.Frame.graphFiles (dir / "double.ogs") (dir / "double.ogp")
  let .ok g := Oath.Frame.decodeGraph s e | throw (IO.userError "double graph")
  require "frozen validation" (double.verify bytes g && double.verify inferred g)
  for c in [{double with witness := 6}, {double with witness := 2^63},
            {double with name := []},
            {double with domain := Term.lam N Y}, {double with function := Term.lam N Z}] do
    require "wrong frozen consumer selection" (!c.verify bytes g)
  let faulty := guardFault g (← guardFaultTables)
  let pair := encodeGraph faulty
  let .ok parsed := Oath.Frame.decodeGraph pair.1 pair.2 | throw (IO.userError "fault graph")
  require "fault injection: changed graph, valid identities"
    (parsed == faulty && pair.1 != s && pair.2 != e && checkGraph Graph.maxFuel parsed)
  r.cli "translator omitted the sum guard" true pair false "" true
  frozenDisagreement "guard" bytes double parsed (2^62) 3 (.trap .overflow (some 0))
  require "inferred addition also requires a guard" (!double.verify inferred parsed)

def contract (dir : System.FilePath) (name : String) : IO (Oath.Module × List Terms) := do
  let s ← Oath.Frame.readFile (dir / s!"{name}.ocs")
  let p ← Oath.Frame.readFile (dir / s!"{name}.ocp")
  let .ok data := Oath.Frame.decode s p | throw (IO.userError name)
  return data

private def remainingTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "remaining" 6
  let f ← frameStart bytes 27
  malformed bytes f [
    ("signed extension",354,0), ("non-Boolean branch",416,4),
    ("cycle",417,0), ("invalid false successor",418,6),
    ("jump out of bounds",507,6), ("wrong block index",509,3),
    ("mismatched TakeSlot",524,2), ("unsupported trap",701,255)]
  let p ← machine bytes
  let mut count := 0
  for x in [:256] do
    for y in [:256] do
      let actual := run p x y
      if x+y ≤ 60 then
        require "remaining return" (actual == some (.normal (60-x-y)))
        count := count + 1
      else require "remaining denial" (actual == some .denied)
  require "remaining admission count" (count == 1891)
  -- Change only the widened addition in the requirement to subtraction.
  let checked ← machine (bytes.set (f+389) 1)
  let inferred ← machine (bytes.set (f+389) 28)
  require "arithmetic in requires traps" (run checked 0 1 == some (.trap .overflow (some 1)))
  require "false inference in requires" (run inferred 0 1 == some (.proofGap (some 1)))
  let (m,ps) ← contract dir "remaining"
  require "remaining validation" (remaining.validate bytes 256 m)
  require "requires outside contract entry" (run p 61 0 .frozen == some (.trap .requiresClause (some 0)))
  for c in [{remaining with witness := [1,0]}, {remaining with witness := [256,0]},
            {remaining with params := [.u16,.u16]}, {remaining with pre := {value := remaining.pre.value}},
            {remaining with post := .any}, {remaining with pre := {value := .lit false}},
            {remaining with pre := {value := .lt (.input 1) (.input 2)}},
            {remaining with post := .predicate {value := .eq (.input 0) (.input 3)}}] do
    require "wrong contract selection" (!c.validate bytes 256 m)
  for (i,v) in [(401,64),(401,65),(418,1),(444,59),(701,5),(410,23)] do
    let changed := bytes.set (f+i) v
    let _ ← machine changed
    require "wrong constant, trap or comparison" (!remaining.validate changed 256 m)
  let some d := m[99]? | throw (IO.userError "missing guard")
  let some body := d.definition | throw (IO.userError "opaque guard")
  -- A beta expansion leaves the proofs valid, including all users of
  -- this binding. The validator nevertheless needs the exact pinned body.
  let n := body.length
  let expanded := body ++ [.con .nat,.lam n (n-1),.con .zero,.app (n+1) (n+2)]
  let altered := m.set 99 {d with definition := some expanded}
  r.raw "definitionally equal guard" true altered ps
  require "changed transparent guard" (!remaining.validate bytes 256 altered)
  -- Keep the real labels and a raw derivation; replace only admission
  -- with an unrelated theorem. The raw module still checks.
  let some live := m.getLast? | throw (IO.userError "missing admission")
  let other := m.dropLast ++ [{live with statement := [.con .nat]}]
  r.raw "unrelated admission" true other (ps.dropLast ++ [[.con .zero]])
  require "unrelated admission rejected" (!remaining.validate bytes 256 other)

private def midpointTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let bytes ← envelope dir "midpoint_u32" 14
  require "midpoint_u32: kernel fixture matches release" (bytes == (← faultBytes "midpoint_u32"))
  let f ← frameStart bytes 36
  malformed bytes f [
    ("cycle on second arm",808,7),
    ("infeasible edge",831,14), ("non-dominating branch register",829,17),
    ("infeasible join read",829,18), ("truncation",872,2)]
  let p ← machine bytes
  let hi := 2^32-1
  for (a,b) in [(0,1),(0,hi),(1,hi),(hi-1,hi),(hi,hi),(hi,0),(0,0)] do
    let expected := if a < b then Outcome.normal ((a+b)/2) else .denied
    require "u32 midpoint" (run p a b == some expected)
  let third ← machine (bytes.set (f+569) 3)
  require "positive constant divisor" (supported (bytes.set (f+569) 3) &&
    run third 0 8 == some (.trap .ensuresClause (some 10)))
  let zero ← machine (bytes.set (f+569) 0)
  let checked ← machine ((bytes.set (f+569) 0).set (f+578) 3)
  require "inferred divisor" (run zero 0 1 == some (.proofGap (some 22)))
  require "checked divisor" (run checked 0 1 == some (.trap .divisionByZero (some 22)))
  let (m,ps) ← contract dir "midpoint_u32"
  require "unreachable short-circuit join changes the roots" (!midpoint.validate (bytes.set (f+689) 4) 256 m)
  require "changed divisor needs a new proof" (!midpoint.validate (bytes.set (f+569) 3) 256 m)
  require "zero divisors cannot reuse the proof" (!midpoint.validate (bytes.set (f+569) 0) 256 m &&
    !midpoint.validate ((bytes.set (f+569) 0).set (f+578) 3) 256 m)
  require "midpoint validation" (midpoint.validate bytes 256 m && checkModule 2000000 m ps)
  let q ← machine (flipBranch bytes)
  require "reversed branch denies witness" (run q 0 1 == some .denied)
  require "reversed branch exposes inferred underflow" (run q 1 0 == some (.proofGap (some 23)))
  -- The native test generates the exact new subject labels. Also reframe
  -- with unrelated labels here: neither semantic verdict can depend on them.
  let relabeled := m.zipIdx.map fun (d,i) => {d with name := s!"d{i}"}
  r.raw "midpoint with fresh labels" true relabeled ps
  require "branch comparison independent of labels"
    (midpoint.validate bytes 256 relabeled && !midpoint.validate (flipBranch bytes) 256 relabeled)

def scalarTests (r : Runner) (dir : System.FilePath) : IO Unit := do
  doubleTests r dir
  remainingTests r dir
  midpointTests r dir
  IO.println "Checked three v33 envelopes, 65536 remaining inputs, malformed frames, guard and branch faults"

end Checks
