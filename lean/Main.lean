import Oath.BIR.Validate
import Oath.BIR.Generic.SafetyWire

open Oath

private def safetySite (text : String) : Option BIR.Generic.Site := do
  let [d,b,i] := text.splitOn "." | none
  let site := BIR.Generic.Site.mk (← d.toNat?) (← b.toNat?) (← i.toNat?)
  guard (text = s!"{site.definition}.{site.block}.{site.pc}")
  return site

-- The caller names the exact checked sites on the original. A producer
-- cannot omit an obligation by deleting its own selection row.
private def replaySafety (bir plan : String) (sites : List String) : IO UInt32 := do
  let some targets := sites.mapM safetySite | return 2
  if targets.isEmpty then return 2
  -- A linked Vec image may include the runtime closure. Use the existing
  -- v31 envelope limit for that input; the candidate keeps its own limit.
  let original ← Frame.readFile bir BIR.Generic.V31.maxWireBytes
  let candidate ← Frame.readFile plan
  if BIR.Generic.Safety.validate (original.data.toList.map UInt8.toNat)
      (candidate.data.toList.map UInt8.toNat) targets then
    IO.println s!"CHECKED safety plan {bir}: {String.intercalate ", " sites}"
    return 0
  IO.eprintln "REJECTED (safety plan): invalid original, plan or guard selection"
  return 1

private def replay (ocs ocp : String) (fuel : Nat) : IO UInt32 := do
  let spec ← Frame.readFile ocs
  let evidence ← Frame.readFile ocp
  match Frame.decode spec evidence with
  | .error msg =>
    IO.eprintln s!"REJECTED (frame): {msg}"
    return 1
  | .ok (m,ps) =>
    if checkModule fuel m ps then
      IO.println s!"CHECKED {ocs}: {m.length} declarations, {ps.length} opaque proofs"
      return 0
    IO.eprintln "REJECTED (checker): ill-formed, type mismatch or exhausted budget"
    return 1

private def replayGraph (ogs ogp : String) (fuel : Nat) : IO UInt32 := do
  let (s,p) ← Frame.graphFiles ogs ogp
  match Frame.decodeGraph s p with
  | .error msg =>
    IO.eprintln s!"REJECTED (frame): {msg}"
    return 1
  | .ok g =>
    if checkGraph fuel g then
      let count := (g.map (·.spec.length)).sum
      IO.println s!"CHECKED {ogs}: {g.length} modules, {count} declarations"
      return 0
    IO.eprintln "REJECTED (checker): ill-formed graph, type mismatch or exhausted budget"
    return 1

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "--safety-plan" :: bir :: plan :: sites =>
      let result ← replaySafety bir plan sites
      if result != 2 then return result
    | "--bir" :: rest =>
      let result ← BIR.Validate.run rest
      if result != 2 then return result
    | "--direct" :: rest =>
      let result ← BIR.Validate.runDirect rest
      if result != 2 then return result
    | "--total" :: rest =>
      let result ← BIR.Validate.runTotal rest
      if result != 2 then return result
    | ["--dag",ogs,ogp] => return ← replayGraph ogs ogp Graph.maxFuel
    | ["--dag",ogs,ogp,"--fuel",n] =>
      if let some fuel := n.toNat? then
        if fuel ≤ Graph.maxFuel then return ← replayGraph ogs ogp fuel
    | [ocs,ocp] => return ← replay ocs ocp 2000000
    | [ocs,ocp,"--fuel",n] =>
      if let some fuel := n.toNat? then
        if fuel ≤ 2000000 then return ← replay ocs ocp fuel
    | _ => pure ()
    IO.eprintln "Usage: oath-replay FILE.ocs FILE.ocp [--fuel N] (0 ≤ N ≤ 2000000)"
    IO.eprintln "       oath-replay --dag FILE.ogs FILE.ogp [--fuel N] (0 ≤ N ≤ 16000000)"
    IO.eprintln "       oath-replay --safety-plan ORIGINAL.bir SAFETY.plan DEFINITION.BLOCK.PC ..."
    IO.eprintln "       oath-replay --bir FILE.ogs FILE.ogp FILE.bir FILE.oath --expect-oath HASH --entry PKG:NAME --platform TARGET --spec-module N [--leaf PKG:NAME]"
    IO.eprintln "       oath-replay --direct FILE.ogs FILE.ogp REF.bir FILE.bir --expect-oath HASH --reference-entry PKG:NAME --entry PKG:NAME --platform TARGET --domain L:H --witness N"
    IO.eprintln "       oath-replay --total FILE.ogs FILE.ogp FILE.bir --entry PKG:NAME --platform TARGET [--leaf PKG:NAME]"
    IO.eprintln "       BIR options: [--opt 0.BLOCK.PC [CANDIDATE.bir] [--release TARGET SYMBOL BEFORE.bir AFTER.bir]]"
    return 2
  catch e =>
    IO.eprintln s!"REJECTED (file): {e}"
    return 2
