import Oath.BIR.Generic.SafetyWire

namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

variable {p : FrameCode} {pl : Plan} {targets : List Site}

-- A write with no derived equality cannot leave a difference on the
-- old value. This applies to either endpoint and to a consumed source.
theorem Write.invalidates {w : Write} {h : Head} {d : Difference}
    (fresh : w.origin = none) (wanted : d ∈ h.differences)
    (changed : ¬ (w.frame d.lower ∧ w.frame d.upper)) :
    covers_state (w.update a z) h = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have ds := (Bool.and_eq_true_iff.mp pass).2
  have rel := List.all_eq_true.mp ds _ wanted
  obtain ⟨r,mem,matchD⟩ := List.any_eq_true.mp rel
  obtain ⟨l,u,_⟩ := of_decide_eq_true matchD
  obtain ⟨old,_,keep⟩ := List.mem_flatMap.mp mem
  simp only [transport,fresh] at keep
  split at keep
  · next valid =>
    obtain rfl := List.mem_singleton.mp keep
    rw [← l,← u] at changed
    exact changed valid
  · contradiction

theorem wrong_layout (wrong : pl.layout ≠ p.layout) : check p targets pl = false :=
  Bool.eq_false_iff.mpr fun ok => wrong (metadata ok).1

theorem missing_target (need : k ∈ targets) (missing : k ∉ pl.sites) :
    check p targets pl = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [(metadata ok).2.1] at missing
  exact missing need

theorem invalid_transfer (pre : Prefix p pl k a (z::zs)) (hit : fetch p.code k = some i)
    (bad : transfer a i.action z (pl.selected k) = none) : check p targets pl = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have pass := pre.scanned ok
  simp only [scan,hit,Option.any_some,bad,Option.any_none,Bool.and_false] at pass
  contradiction

-- Every syntactic predecessor is checked, even if the producer never
-- visited the block and even if the comparison appears impossible.
theorem missing_predecessor (pre : Prefix p pl k a []) (hit : fetch p.code k = some i)
    (failed : pl.exits a i.action = false) : check p targets pl = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have pass := pre.scanned ok
  rw [scan,hit,Option.any_some,failed,Bool.and_false] at pass
  contradiction

theorem missing_branch (pre : Prefix p pl k a []) (hit : fetch p.code k = some i)
    (branch : i.action = .branch c y n)
    (bad : pl.branch a c true y = false ∨ pl.branch a c false n = false) :
    check p targets pl = false := by
  apply missing_predecessor pre hit
  rw [branch]
  change (_ && pl.branch a c true y && pl.branch a c false n) = false
  rcases bad with h|h <;> simp only [h,Bool.and_false,Bool.false_and]

theorem unsafe_visit (input : p.Input s) (need : k ∈ targets)
    (seen : ReachableAt p.code (.run s,w) k t u) (hit : fetch p.code k = some i)
    (act : i.action = .guard c .checked) (bad : ¬ Precondition c t u.memory) (plan : Plan) :
    check p targets plan = false :=
  Bool.eq_false_iff.mpr fun ok => bad (sound ok input w k need t u seen i c hit act)

end Oath.BIR.Generic.Safety
