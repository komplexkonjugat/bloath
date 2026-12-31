import Oath.Wasm.LLVM.Fallback.Refinement

/- The consumer chooses the whole key and baseline table. Installation
   (including the route's actual ABI, memory and service obligations) is
   a host check. Reopen the ordinary file in private storage and check
   its contents with no producer hints before calling the consumer. -/
namespace Oath.Wasm.LLVM.Fallback
open Ground
open GroundGate (Key Route)
set_option backward.match.sparseCases false

structure Consumer where
  source : SourceGate
  baseline : Lookup
  digest : Bytes → GroundGate.Bytes
  install : Key → Route → Bytes → Bool

def policy (c : Consumer) (offer : Offer) : Ledger.Policy Bytes (Option Sidecar) Method :=
  ⟨driver c.source c.baseline,offer,c.digest,c.install⟩

def recheck (base : Lookup) (k : Key) (r : Route) (bs : Bytes) :=
  match r with
  | .llvm => fast base k bs none
  | .structural => (Fallback.emit k).any fun (pair : Bytes × Method) => structural k bs pair.2

structure Stage where
  entries : List String
  hint : Option Sidecar
  artifact : Ledger.Seal Bytes

def filename := "entry.wasm"
def stagedPath (dir : System.FilePath) : System.FilePath := ⟨dir.toString ++ "/" ++ filename⟩

def publish (c : Consumer) (k : Key) (offer : Offer) (sent : List Key) (st : Stage) :=
  decide (st.entries = [filename] ∧ st.hint = none) &&
    recheck c.baseline k st.artifact.route st.artifact.file &&
    Ledger.deliver (policy c offer) [[k]] [sent] [⟨k,true,some st.artifact⟩]

theorem published (ok : publish c k offer sent st = true) :
    st.entries = [filename] ∧ st.hint = none ∧
    recheck c.baseline k st.artifact.route st.artifact.file = true ∧ c.source k = true ∧
    (build c.source c.baseline k offer).output = some (st.artifact.route,st.artifact.file) ∧
    Refines c.baseline k st.artifact.route st.artifact.file ∧
    c.install k st.artifact.route st.artifact.file = true ∧
    st.artifact.digest = c.digest st.artifact.file ∧ st.artifact.installation = k.installation := by
  obtain ⟨checks,delivered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨stage,pass⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨clean,empty⟩ := of_decide_eq_true stage
  obtain ⟨_,mem,yes,selected,sound,install,digest,contract⟩ :=
    Ledger.delivered (G := Refines c.baseline) (p := policy c offer) fast_sound structural_sound
      delivered (k := k) (.head _)
  cases List.mem_singleton.mp mem
  exact ⟨clean,empty,pass,yes,selected,sound,install,digest,contract⟩

def readStage (c : Consumer) (k : Key) (r : Route) (dir : System.FilePath) : IO (Option Stage) := do
  unless (← dir.symlinkMetadata).type == .dir do return none
  let path := stagedPath dir
  unless (← path.symlinkMetadata).type == .file do return none
  let file := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
  let entries := (← dir.readDir).toList.map (·.fileName)
  return some ⟨entries,none,⟨r,file,c.digest file,k.installation⟩⟩

structure Report where
  sent : Option Key
  row : Ledger.Row Bytes

-- Only bytes are written, always under a consumer-owned basename. A
-- missing proposal and a rejected proposal have identical retry inputs.
-- Late failure cannot cause a retry or alter the source verdict.
def withBuild (c : Consumer) (k : Key)
    (llvm : Key → IO (Option (Bytes × Option Sidecar)))
    (consume : System.FilePath → Ledger.Seal Bytes → IO Unit) : IO Report := do
  unless c.source k do return ⟨none,⟨k,false,none⟩⟩
  let proposal ← try llvm k catch _ => pure none
  let offer : Offer := fun key => if key = k then proposal else none
  let result := build c.source c.baseline k offer
  let failed : Report := ⟨result.sent,⟨k,result.source,none⟩⟩
  let some (r,bs) := result.output | return failed
  let replay : Offer := if result.sent.isSome then fun _ => none else offer
  try
    IO.FS.withTempDir fun dir => do
      unless (← dir.symlinkMetadata).type == .dir && (← dir.readDir).isEmpty do return failed
      let path := stagedPath dir
      IO.FS.writeBinFile path ⟨(bs.map Nat.toUInt8).toArray⟩
      let some st ← readStage c k r dir | return failed
      unless publish c k replay result.sent.toList st do return failed
      consume path st.artifact
      return ⟨result.sent,⟨k,result.source,some st.artifact⟩⟩
  catch _ => return failed

end Oath.Wasm.LLVM.Fallback
