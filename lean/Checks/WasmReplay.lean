import Oath.Wasm.Replay.Validate

namespace Checks.Wasm.Replay
open Oath.Wasm.Replay Oath.Ground
open Oath.BIR.Generic (Action Code)
set_option backward.match.sparseCases false

variable {p q : Pin} {read : Reader} {kind : String} {w : Witness}
  {digest : GroundGate.Digest} {receipt : List Oath.Wasm.Bytes} {hint : Option Index}

theorem substituted (bad : q ≠ p) : replay kind read digest p q w receipt hint = false :=
  Bool.eq_false_iff.mpr fun ok => bad (replayed ok).2.1

theorem evidence (ok : replay kind read digest p q w receipt hint) :
    Authorized read p w ∧ p.links.valid p.source.target (octets p.symbol) p.widths := by
  obtain ⟨_,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,yes⟩ := (Option.any_eq_true ..).mp pass
  have pub := (Bool.and_eq_true_iff.mp yes).2
  have gate := (delivered pub).1
  simp only [sourceGate,Bool.and_eq_true_iff] at gate
  exact ⟨(authorized gate.1.1.1.2).1,gate.2⟩

-- A body index cannot supply a missing source fact. The implication
-- holds for every possible hint, including one computed on a different
-- source whose lowering has the same bytes and instruction count.
theorem hidden (bad : replay kind read digest p q w receipt none = false) :
    ∀ hint, replay kind read digest p q w receipt hint = false :=
  fun _ => Bool.eq_false_iff.mpr fun ok => Bool.false_ne_true (bad.symm.trans (replayed ok).2.2.2.1)

private def rows (xs : List Action) : Code :=
  xs.zipIdx.map fun (a,i) => (⟨0,0,i⟩,{action := a,first := i,stop := i+1,fields := [⟨i,i+1,.arithmetic⟩]})

-- Same physical byte and edit, different source operands or origin.
def shift :=
  let c := Oath.BIR.Generic.Check.arithmetic 2 ⟨32,false⟩ .shr 0 1
  let r : Oath.BIR.Generic.Batch.Request := ⟨⟨0,0,0⟩,0,c,none,[⟨0,1,.arithmetic⟩]⟩
  let code := rows [.guard c .checked,.ret 2]
  let valid := Oath.BIR.Generic.Batch.recover ⟨[],2,0,[⟨0,0,2⟩],code,none⟩ [13,0] [33,0]
  valid r && !valid {r with check := .arithmetic 2 ⟨32,false⟩ .shr 1 0} &&
    !valid {r with origin := some 0} && !valid {r with fields := [⟨1,2,.arithmetic⟩]}

end Checks.Wasm.Replay
