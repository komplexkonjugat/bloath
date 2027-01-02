import Oath.BIR.Manifest

namespace Oath.BIR.Standalone
open Lean (Json)
open Generic

private def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def image (file : String) (limit := Validate.compactLimit) : IO (List Nat) := do
  return (← Files.readFile file limit).data.toList.map UInt8.toNat

private def report (result : Except String String) : IO UInt32 := do
  match result with
  | .error msg => IO.eprintln s!"REJECTED (BIR): {msg}"; return 1
  | .ok msg => IO.println s!"CHECKED BIR {msg}"; return 0

private def signature (wire : List Nat) (entry platform : String) : Except String Entry.Signature := do
  let some m := V31.decodeModule wire | throw "BIR decode"
  unless Validate.plainEntry m do throw "entry ownership"
  let some s := Entry.select m (octets entry) | throw "wrong linked entry"
  unless s.target == octets platform do throw "wrong platform"
  return s

def descriptor (args : List String) : IO UInt32 := do
  let [file,"--entry",entry,"--platform",platform,"--expect-oath",hash,"--witness",values] := args
    | return 2
  let some xs := (values.splitOn ",").mapM String.toNat? | return 2
  let wire ← image file V31.maxWireBytes
  report do
    let s ← signature wire entry platform
    unless Pin.entry ⟨octets entry,wire,s,xs⟩ hash wire do throw "descriptor, oath hash or admission witness"
    return s!"descriptor only {entry} {platform} oath hash {hash}"

end Oath.BIR.Standalone
