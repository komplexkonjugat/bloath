import Oath.X64.LLVM.Fallback.Refinement

/- The installation check belongs to the consumer. Its meaning (CPU,
   loader, TLS, stack and services) remains a host obligation. Recheck
   the file read back from staging without using any producer index.
   Neither a late failure nor a changed file can trigger another route. -/
namespace Oath.X64.LLVM.Fallback
open Ground
open GroundGate (Key Route)
set_option backward.match.sparseCases false

structure Consumer where
  source : SourceGate
  digest : Bytes → GroundGate.Bytes
  install : Key → Route → Bytes → Bool

def recheck (k : Key) (r : Route) (elf : Bytes) :=
  match r with
  | .llvm => fast k elf none
  | .structural => structural k elf ()

def policy (c : Consumer) (offer : Offer) : Ledger.Policy Bytes (Option Hint) Unit :=
  ⟨driver c.source,offer,c.digest,c.install⟩

structure Stage where
  entries : List String
  hint : Option Hint
  artifact : Ledger.Seal Bytes

def filename := "entry.so"

-- A fixed Linux basename. No component is supplied by the compiler.
def stagedPath (dir : System.FilePath) : System.FilePath := ⟨dir.toString ++ "/" ++ filename⟩

def publish (c : Consumer) (k : Key) (offer : Offer) (sent : List Key) (st : Stage) :=
  decide (st.entries = [filename] ∧ st.hint = none) &&
    recheck k st.artifact.route st.artifact.file &&
    Ledger.deliver (policy c offer) [[k]] [sent] [⟨k,true,some st.artifact⟩]

theorem published (ok : publish c k offer sent st = true) :
    st.entries = [filename] ∧ st.hint = none ∧ c.source k = true ∧
    (build c.source k offer).output = some (st.artifact.route,st.artifact.file) ∧
    Refines k st.artifact.route st.artifact.file ∧
    c.install k st.artifact.route st.artifact.file = true ∧
    st.artifact.digest = c.digest st.artifact.file ∧ st.artifact.installation = k.installation := by
  obtain ⟨tests,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨clean,empty⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp tests).1
  obtain ⟨_,mem,yes,selected,sound,install,digest,contract⟩ :=
    Ledger.delivered (G := Refines) (p := policy c offer) fast_sound structural_sound accepted
      (k := k) (.head _)
  cases List.mem_singleton.mp mem
  exact ⟨clean,empty,yes,selected,sound,install,digest,contract⟩

-- Only an ordinary file in a new private directory can be consumed.
-- Directory enumeration includes unexpected objects and sidecars.
def readStage (c : Consumer) (k : Key) (r : Route) (dir : System.FilePath) : IO (Option Stage) := do
  let path := stagedPath dir
  unless (← path.symlinkMetadata).type == .file do return none
  let file := (← IO.FS.readBinFile path).data
  let entries := (← dir.readDir).toList.map (·.fileName)
  return some ⟨entries,none,⟨r,file,c.digest file,k.installation⟩⟩

structure Report where
  sent : Option Key
  row : Ledger.Row Bytes

-- The producer may use its own scratch space. It has no handle on the
-- later destination, and the structural producer is the pure emit above.
-- Run the consumer while the private file still exists. Keep the source
-- verdict even on a failed write, failed validation or installation miss.
def withBuild (c : Consumer) (k : Key)
    (llvm : Key → IO (Option (Bytes × Option Hint)))
    (consume : System.FilePath → Ledger.Seal Bytes → IO Unit) : IO Report := do
  unless c.source k do return ⟨none,⟨k,false,none⟩⟩
  let proposal ← try llvm k catch _ => pure none
  let offer := fun key => if key = k then proposal else none
  let result := build c.source k offer
  let failed : Report := ⟨result.sent,⟨k,result.source,none⟩⟩
  let some (r,elf) := result.output | return failed
  try
    IO.FS.withTempDir fun dir => do
      unless (← dir.readDir).isEmpty do return failed
      let path := stagedPath dir
      IO.FS.writeBinFile path ⟨elf⟩
      let some st ← readStage c k r dir | return failed
      unless publish c k offer result.sent.toList st do return failed
      consume path st.artifact
      return ⟨result.sent,⟨k,result.source,some st.artifact⟩⟩
  catch _ => return failed

end Oath.X64.LLVM.Fallback
