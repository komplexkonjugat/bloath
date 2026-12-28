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

theorem unsafe_visit (input : p.Input s w.memory) (need : k ∈ targets)
    (seen : ReachableAt p.code (.run s,w) k t u) (hit : fetch p.code k = some i)
    (act : i.action = .guard c .checked) (bad : ¬ Precondition c t u.memory) (plan : Plan) :
    check p targets plan = false :=
  Bool.eq_false_iff.mpr fun ok => bad (sound ok input k need t u seen i c hit act)

theorem unsafe_index (input : p.Input s w.memory) (need : k ∈ targets)
    (seen : ReachableAt p.code (.run s,w) k t u) (hit : fetch p.code k = some i)
    (act : i.action = .guard c mode) (bad : ¬ Precondition c t u.memory) (plan : Plan) :
    check p targets plan = false :=
  Bool.eq_false_iff.mpr fun ok => bad (guards ok input k need t u seen i c mode hit act)

theorem outside {k : Container} (input : p.Input s w.memory) (need : site ∈ targets)
    (seen : ReachableAt p.code (.run s,w) site t u) (hit : fetch p.code site = some i)
    (op : i.action = .guard (k.check slot ix r load) mode)
    (bad : raw u.memory t (.slot slot) ≤ raw u.memory t (.reg ix)) (plan : Plan) :
    check p targets plan = false :=
  Bool.eq_false_iff.mpr fun ok => Nat.not_lt_of_ge bad (memory_sound ok input need seen hit op).2.2.1

theorem wrong_storage {k : Container} (input : p.Input s w.memory) (need : site ∈ targets)
    (seen : ReachableAt p.code (.run s,w) site t u) (hit : fetch p.code site = some i)
    (op : i.action = .guard (k.check slot ix r load) mode)
    (bad : ∀ v, t.frame.get (.slot slot) = some v → ¬ Typed u.memory (.slot slot) k v) (plan : Plan) :
    check p targets plan = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨v,read,valid⟩ := (memory_sound ok input need seen hit op).1
  exact bad v read valid

theorem stale_loan {m : Memory} (missing : m.region ticket slot kind = none) :
    ¬ Typed m (.slot slot) (Container.loan width kind extent) (.loan ticket) := by
  intro valid
  cases kind <;> cases valid <;> rename_i live <;> rw [missing] at live <;> contradiction

theorem wrong_extent {m : Memory} (wrong : actual ≠ expected ∨ n ≠ size) :
    ¬ Typed m x (.seq ⟨expected,.owned size⟩) (.owned actual n cells) := by
  intro valid
  cases valid
  exact wrong.elim (· rfl) (· rfl)

theorem wrong_width {m : Memory} (wrong : actual ≠ expected) :
    ¬ Typed m x (.buf expected false) (.buffer (.word actual) n cells) := by
  intro valid
  cases valid
  exact wrong rfl

theorem missing_index {k : Container} (input : p.Input s w.memory) (need : site ∈ targets)
    (seen : ReachableAt p.code (.run s,w) site t u) (hit : fetch p.code site = some i)
    (op : i.action = .guard (k.check slot ix r load) mode)
    (gone : operand t 64 ix = none) (plan : Plan) :
    check p targets plan = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have live := (memory_sound ok input need seen hit op).2.1
  rw [gone] at live
  contradiction

theorem empty_pop (input : p.Input s w.memory) (need : site ∈ targets)
    (seen : ReachableAt p.code (.run s,w) site t u) (hit : fetch p.code site = some i)
    (op : i.action = .guard (.bufPop d slot width) mode)
    (empty : owner t slot width = some (0,cells)) (plan : Plan) :
    check p targets plan = false :=
  unsafe_index input need seen hit op (bufPop_empty empty d u.memory i.origin).1 plan

-- Either orientation matters: the length may be the upper bound of
-- an index or the lower bound of a word used to narrow a later cut.
def Abstract.Detached (a : Abstract) (x : Loc) :=
  ∀ d ∈ a.differences, d.lower ≠ x ∧ d.upper ≠ x

variable {a : Abstract} {d : Difference} {h : Head}

theorem Abstract.Detached.no_gap (gone : a.Detached x) (touches : d.lower = x ∨ d.upper = x) :
    a.establishes d = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨r,mem,h⟩ := List.any_eq_true.mp pass
  obtain ⟨l,u,_⟩ := of_decide_eq_true h
  exact touches.elim (fun h => (gone r mem).1 (l.trans h)) (fun h => (gone r mem).2 (u.trans h))

theorem Abstract.Detached.no_cut (gone : a.Detached x) (want : d ∈ h.differences)
    (touches : d.lower = x ∨ d.upper = x) : covers_state a h = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 _ want
  rw [gone.no_gap touches] at hit
  contradiction

theorem Write.detach {w : Write} {cell : Cell} {obj : Option Object} (fresh : w.origin = none)
    (affected : ¬w.frame x ∨ a.Detached x) :
    (w.install a cell obj).Detached x := by
  intro d h
  obtain ⟨old,mem,keep⟩ := List.mem_flatMap.mp h
  simp only [transport,fresh] at keep
  split at keep
  · next valid =>
    obtain rfl := List.mem_singleton.mp keep
    rcases affected with bad|gone
    · exact ⟨fun eq => bad (eq ▸ valid.1),fun eq => bad (eq ▸ valid.2)⟩
    · exact gone _ mem
  · contradiction

theorem replaced (a : Abstract) (x : Loc) (b : Object) :
    (replace a x b).Detached x :=
  Write.detach (w := {dst := x}) rfl (.inl fun f => f.1 rfl)

theorem forgotten (a : Abstract) (x : Loc) :
    (forget a x).Detached x ∧ (forget a x).objects x = none :=
  ⟨Write.detach (w := {dst := x}) rfl (.inl fun f => f.1 rfl),by simp [forget,Write.install]⟩

-- A consuming move can transfer inequalities to the new owner, but
-- cannot frame the old owner or keep using its former slot as an alias.
theorem consumed (a : Abstract) (ne : x ≠ y) (b : Object) :
    let t := moveObject a y x true b
    t.objects x = none ∧ t.get x = none ∧ t.Detached x ∧ ∀ z, t.source z = z := by
  intro t
  refine ⟨by simp [t,moveObject,moveWrite,Write.install,ne],
    by simp [t,moveObject,moveWrite,Write.install,ne],?_,fun _ => rfl⟩
  intro d h
  obtain ⟨old,_,keep⟩ := List.mem_flatMap.mp h
  simp only [Write.transport,moveWrite,ite_true,List.mem_append] at keep
  rcases keep with (h|h)|h
  · split at h
    · next f =>
      obtain rfl := List.mem_singleton.mp h
      exact ⟨fun eq => f.1.2 (congrArg some eq),fun eq => f.2.2 (congrArg some eq)⟩
    · contradiction
  · split at h
    · next f =>
      obtain rfl := List.mem_singleton.mp h
      exact ⟨fun eq => f.2.2 (congrArg some eq),Ne.symm ne⟩
    · contradiction
  · split at h
    · next f =>
      obtain rfl := List.mem_singleton.mp h
      exact ⟨Ne.symm ne,fun eq => f.2.1.2 (congrArg some eq)⟩
    · contradiction

variable {d : Nat} {index length : Interval}

theorem push_detaches (ok : resize a z (.push slot r width) = some b) :
    b.Detached (.slot slot) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · cases rest; exact replaced _ _ _
  · contradiction

theorem pop_detaches (ok : pop a d slot width mode z selected = some b) :
    b.Detached (.slot slot) ∧ b.Detached (.reg d) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · cases rest
    exact ⟨Write.detach rfl (.inr (replaced _ _ _)),Write.detach rfl (.inl fun f => f.1 rfl)⟩
  · contradiction

theorem truncate_detaches (ok : resize a z (.truncate slot r width) = some b) :
    b.Detached (.slot slot) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · cases rest; exact replaced _ _ _
  · contradiction

theorem stale_index (gone : a.Detached (.slot slot)) (overlap : length.lo ≤ index.hi) :
    a.inside slot r length index = false := by
  have no := gone.no_gap (d := ⟨.reg r,.slot slot,1⟩) (.inr rfl)
  simp only [Abstract.inside,no,Bool.or_false,decide_eq_false (Nat.not_lt.mpr overlap)]

theorem insufficient_gap (overlap : length.lo ≤ index.hi)
    (weak : ∀ q ∈ a.differences, q.lower = .reg r → q.upper = .slot slot → q.gap = 0) :
    a.inside slot r length index = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases Bool.or_eq_true_iff.mp ok with lt|ok
  · exact Nat.not_lt_of_ge overlap (of_decide_eq_true lt)
  obtain ⟨q,mem,test⟩ := List.any_eq_true.mp ok
  obtain ⟨lo,hi,gap⟩ := of_decide_eq_true test
  rw [weak q mem lo hi] at gap
  exact Nat.not_succ_le_zero _ gap

-- No inherited difference can authorize a fresh index into a resized
-- object. An independent interval proof against its new length is fine.
theorem detached_access {k : Container} (gone : a.Detached (.slot slot))
    (live : a.object slot k = some length) (ix : a.operand ⟨64,false⟩ r = some index)
    (overlap : length.lo ≤ index.hi) :
    access a k slot r v load mode z true = none := by
  simp [access,live,ix,stale_index gone overlap]

end Oath.BIR.Generic.Safety
