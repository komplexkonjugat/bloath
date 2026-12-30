import Oath.BIR.Standalone
import Oath.BIR.Generic.SafetyAuthorization

open Oath

private def safetySite (text : String) : Option BIR.Generic.Site := do
  let [d,b,i] := text.splitOn "." | none
  let site := BIR.Generic.Site.mk (← d.toNat?) (← b.toNat?) (← i.toNat?)
  guard (text = s!"{site.definition}.{site.block}.{site.pc}")
  return site

-- The original and entry are consumer inputs. Only the checked selection
-- has a replacement image. Mixed frames require a second, read-only plan.
private def replaySafety (bir plan entry : String) (options : List String) : IO UInt32 := do
  let (edited,rest) := match options with
    | "--edited" :: path :: more => (some path,more)
    | _ => (none,options)
  let (inferred,sites) := match rest with
    | "--inferred" :: path :: more => (some path,more)
    | _ => (none,rest)
  let some targets := sites.mapM safetySite | return 2
  -- A linked Vec image may include the runtime closure. Use the existing
  -- v32 envelope limit for that input; the candidate keeps its own limit.
  let original ← Frame.readFile bir BIR.Generic.V31.maxWireBytes
  let candidate ← Frame.readFile plan
  let other ← inferred.mapM fun path => do
    return (← Frame.readFile path).data.toList.map UInt8.toNat
  let src := original.data.toList.map UInt8.toNat
  let dst ← match edited with
    | some path => (fun b => b.data.toList.map UInt8.toNat) <$> Frame.readFile path BIR.Generic.V31.maxWireBytes
    | none => pure src
  if BIR.Generic.Safety.replay (entry.toUTF8.data.toList.map UInt8.toNat) src dst
      ⟨candidate.data.toList.map UInt8.toNat,other⟩ targets then
    IO.println s!"CHECKED safety plan {bir}: {String.intercalate ", " sites}"
    return 0
  IO.eprintln "REJECTED (safety plan): invalid entry, original, plan, guard selection or edit"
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
    | "--ocv" :: rest =>
      let result ← BIR.Standalone.counter rest
      if result != 2 then return result
    | "--contract" :: rest =>
      let result ← BIR.Standalone.contract rest
      if result != 2 then return result
    | "--descriptor" :: rest =>
      let result ← BIR.Standalone.descriptor rest
      if result != 2 then return result
    | "--equiv" :: rest | "--swap" :: rest =>
      let result ← BIR.Standalone.pair (if args.head? == some "--swap" then .swap else .equiv) rest
      if result != 2 then return result
    | "--safety-plan" :: bir :: plan :: "--entry" :: entry :: options =>
      let result ← replaySafety bir plan entry options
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
    IO.eprintln "       oath-replay --ocv FILE.ocv FILE.bir --entry PKG:NAME --platform TARGET --binding HASH --point JSON POLICY"
    IO.eprintln "       POLICY: --contract | --total [--leaf PKG:NAME] | --oath FILE.oath --expect-oath HASH --spec-module N [--leaf PKG:NAME]"
    IO.eprintln "               --reference REF.bir --reference-entry PKG:NAME --reference-binding HASH --expect-oath HASH --domain L:H --witness N"
    IO.eprintln "       oath-replay --dag FILE.ogs FILE.ogp [--fuel N] (0 ≤ N ≤ 16000000)"
    IO.eprintln "       oath-replay --safety-plan ORIGINAL.bir SAFETY.plan --entry PKG:NAME [--edited EDITED.bir] [--inferred INFERRED.plan] [DEFINITION.BLOCK.PC ...]"
    IO.eprintln "       oath-replay --bir FILE.ogs FILE.ogp FILE.bir FILE.oath --expect-oath HASH --entry PKG:NAME --platform TARGET --spec-module N [--leaf PKG:NAME]"
    IO.eprintln "       oath-replay --direct FILE.ogs FILE.ogp REF.bir FILE.bir --expect-oath HASH --reference-entry PKG:NAME --entry PKG:NAME --platform TARGET --domain L:H --witness N"
    IO.eprintln "       oath-replay --total FILE.ogs FILE.ogp FILE.bir --entry PKG:NAME --platform TARGET [--leaf PKG:NAME]"
    IO.eprintln "       oath-replay --contract FILE.ocs FILE.ocp FILE.bir CONTRACT.json --entry PKG:NAME --platform TARGET [--fuel N]"
    IO.eprintln "       oath-replay --descriptor FILE.bir --entry PKG:NAME --platform TARGET --expect-oath HASH --witness 0[,0...]"
    IO.eprintln "       oath-replay {--equiv|--swap} FILE.ogs FILE.ogp LEFT.bir RIGHT.bir LEFT.oath RIGHT.oath --expect-oath HASH --left-entry PKG:NAME --right-entry PKG:NAME --platform TARGET --spec-module N [--left-leaf PKG:NAME] [--right-leaf PKG:NAME]"
    IO.eprintln "       --bir, --direct, --total: [--opt 0.BLOCK.PC ... [CANDIDATE.bir] [--release TARGET SYMBOL BEFORE.bir AFTER.bir]]"
    return 2
  catch e =>
    IO.eprintln s!"REJECTED (file): {e}"
    return 2
