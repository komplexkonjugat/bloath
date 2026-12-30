import Oath.Wasm.LLVM.Fallback.Build

namespace Checks.Wasm.Fallback
open Oath.Ground Oath.Wasm Oath.Wasm.LLVM Oath.Wasm.LLVM.Fallback
open GroundGate (Key)
set_option backward.match.sparseCases false

-- This tiny ill-formed link exercises the same driver as the release
-- tests. Source authorization is a separate input in both cases.
def key : Key :=
  let pair : GroundGate.Pair := ⟨[],[],[]⟩
  ⟨GroundGate.wasm,[1],[27],[("src",[0])],["entry"],[⟨[1],[1],"entry",pair,pair⟩]⟩

def failure :=
  let yes := fun (_ : Key) => true
  let noBase := fun (_ : Key) => none
  let proposal := fun (_ : Key) => some ([0],some [])
  let refused := build (fun _ => false) noBase key proposal
  let retry := build yes noBase key proposal
  let c : Consumer := ⟨yes,noBase,id,fun _ _ _ => true⟩
  let p := policy c proposal
  let log : List (Ledger.Row Bytes) := [⟨key,true,none⟩]
  !refused.source && refused.sent.isNone && refused.output.isNone &&
    retry.source && decide (retry.sent = some key) && retry.output.isNone &&
    decide (Ledger.Audit p [[key]] [[key]] log) && !decide (Ledger.Complete log) &&
    !Ledger.deliver p [[key]] [[key]] log

theorem changed {c : Consumer} {st : Stage}
    (selected : (build c.source c.baseline k offer).output = some (r,bs))
    (other : st.artifact.file ≠ bs) : publish c k offer sent st = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,hit,_⟩ := published ok
  exact other (Prod.mk.inj (Option.some.inj (hit.symm.trans selected))).2

theorem regenerated (failed : fast base k bs none = false) (hint : Sidecar) :
    fast base k bs (some hint) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  simp only [fast,Option.any_eq_true,Bool.and_eq_true_iff] at ok
  obtain ⟨s,read,a,found,h,side,_,yes⟩ := ok
  apply Bool.false_ne_true
  rw [← failed]
  simp only [fast,Option.any_eq_true,Bool.and_eq_true_iff]
  exact ⟨s,read,a,found,h,side,rfl,yes⟩

end Checks.Wasm.Fallback
