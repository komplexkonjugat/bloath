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
    (bad : advanceFacts p.closure a i.action z (pl.selected k) = none) : check p targets pl = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have pass := pre.scanned ok
  simp only [scan,hit,Option.any_some,bad,Option.any_none,Bool.and_false] at pass
  contradiction

-- Every syntactic predecessor is checked, even if the producer never
-- visited the block and even if the comparison appears impossible.
theorem missing_predecessor (pre : Prefix p pl k a []) (hit : fetch p.code k = some i)
    (failed : pl.exits p a i.action = false) : check p targets pl = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have pass := pre.scanned ok
  rw [scan,hit,Option.any_some,failed,Bool.and_false] at pass
  contradiction

theorem missing_branch (pre : Prefix p pl k a []) (hit : fetch p.code k = some i)
    (branch : i.action = .branch c y n)
    (bad : pl.branch p a c true y = false ∨ pl.branch p a c false n = false) :
    check p targets pl = false := by
  apply missing_predecessor pre hit
  rw [branch]
  change (_ && pl.branch p a c true y && pl.branch p a c false n) = false
  rcases bad with h|h <;> simp only [h,Bool.and_false,Bool.false_and]

theorem unsafe_visit (input : p.Input s w.memory) (need : k ∈ targets)
    (seen : ReachableAt p.code (.run s,w) k t u) (hit : fetch p.code k = some i)
    (act : i.action = .guard c .checked) (bad : ¬ Precondition c t u.memory) (plan : Plan) :
    check p targets plan = false :=
  Bool.eq_false_iff.mpr fun ok => bad (sound ok input k need t u seen i c hit act)

-- A single visit with a different permitted NaN payload suffices.
-- This does not require the canonical execution to reach the guard.
theorem unsafe_wide_visit (input : p.Input s w.memory) (need : point t ∈ targets)
    (seen : WideReachable p.code (.run s,w) (.run t,u)) (hit : fetch p.code (point t) = some i)
    (act : i.action = .guard c mode) (bad : ¬ Precondition c t u.memory) (plan : Plan) :
    check p targets plan = false :=
  Bool.eq_false_iff.mpr fun ok => bad (wide_guards ok input t u seen need i c mode hit act).1

theorem zero_divisor (input : p.Input s w.memory) (need : point t ∈ targets)
    (seen : WideReachable p.code (.run s,w) (.run t,u)) (hit : fetch p.code (point t) = some i)
    (act : i.action = .guard (.arithmetic dst ty .div x y) mode)
    (zero : word t y = some 0) (plan : Plan) : check p targets plan = false := by
  apply unsafe_wide_visit input need seen hit act _ plan
  intro pass
  obtain ⟨_,_,_,_,read,_,_,ok⟩ := arithmetic_iff.mp pass
  cases Option.some.inj (read.symm.trans zero)
  contradiction

-- The suffix can include exact transports and branches on the result.
-- One permitted quiet word leading to a zero divisor rules out every
-- plan for that selection, even if a different word bypasses the site.
theorem reduction_refused (input : p.Input s w.memory) (need : point t ∈ targets)
    (before : WideReachable p.code (.run s,w) (.run r,v))
    (atSum : fetch p.code (point r) = some row)
    (sum : row.action = .simd d ty (.reduceAdd x) bytes) (multi : 2 ≤ ty.count)
    (nan : ty.eval r (.reduceAdd x) = some (.word ty.format.nan)) (allowed : Quiet ty.format b)
    (after : WideReachable p.code (.run (r.write d (.word b)),v) (.run t,u))
    (hit : fetch p.code (point t) = some i) (act : i.action = .guard (.arithmetic dst int .div y z) mode)
    (zero : word t z = some 0) (plan : Plan) : check p targets plan = false :=
  zero_divisor input need (WideReachable.append (before.step (.lanes atSum sum nan
    (.sum rfl multi (Produced.quiet.mpr allowed)))) after) hit act zero plan

theorem missing_selection (guarded : p.guardFree = false) (plan : Plan) :
    check p [] plan = false := by simp [check,guarded]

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

theorem cleanup_detaches (a : Facts) (slot : Nat) :
    let b := a.released slot
    b.base.Detached (.slot slot) ∧ b.base.objects (.slot slot) = none ∧
      b.base.get (.slot slot) = none ∧ b.data (.slot slot) = none ∧ b.last = none ∧
      ∀ x, b.base.source x = x := by
  intro b
  exact ⟨(forgotten _ _).1,(forgotten _ _).2,by simp [b,Facts.released,forget,Write.install],
    by simp [b,Facts.released],rfl,fun _ => rfl⟩

theorem inactive_arm {a : Facts} {id : Nat} (known : a.data x = some (.fields (.variant id tag) fields))
    (wrong : id ≠ decl ∨ tag ≠ k) :
    advanceFacts c a (.variantRead dst decl x k i bytes) z selected = none := by
  have miss : a.field x (.variant decl k) i = none := by
    unfold Facts.field
    rw [known]
    have ne : Form.variant id tag ≠ .variant decl k := by
      intro eq
      cases eq
      exact wrong.elim (· rfl) (· rfl)
    change (guard (Form.variant id tag = .variant decl k) : Option Unit).bind _ = none
    unfold guard
    rw [ite_eq_right ne]
    rfl
  cases selected
  · have no : a.readField dst x (.variant decl k) i z = none := by
      simp [Facts.readField,miss]
    have absent : effect c a z (.variantRead dst decl x k i bytes) = none := by
      change (match a.readField dst x (.variant decl k) i z with
        | some b => some b
        | none => guarded a (.variantRead dst decl x k i bytes) z false) = none
      rw [no]
      rfl
    simp only [advanceFacts,Bool.false_eq_true,ite_false,absent]
    rfl
  · rfl

theorem narrow_call {c : Closure} {a : Facts} {z : Interval}
    (narrow : ¬(full ⟨width,false⟩).within z) : callStep c a dst width g args z = none := by
  simp [callStep,guard,narrow]

theorem unverified_call {c : Closure} {a : Facts}
    (outside : c.accepts [] g args = false ∨
      ∀ get, callArgs a.base args = some get →
        helper c c.code.length [g] ⟨g,0,0⟩ (arguments get) width = false) :
    callStep c a dst width g args z = none := by
  cases eq : callStep c a dst width g args z with
  | none => rfl
  | some b =>
    obtain ⟨_,eligible,rest⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,verified,_⟩ := Option.bind_eq_some_iff.mp rest
    rcases outside with bad|bad
    · rw [bad] at eligible; contradiction
    · rw [bad _ get] at verified; contradiction

theorem narrow_nan {t : Simd} {a : Facts} {z : Interval}
    (live : a.vector t (.reg x) = some true) (multi : 2 ≤ t.count)
    (missing : ¬ z.Mem (t.format.nan+1)) :
    simdStep a dst t (.reduceAdd x) z = none := by
  have sub : (quietRange t.format).within z = false := Bool.eq_false_iff.mpr fun h =>
    missing (Interval.weaken (quiet_mem (Produced.alternative t.format).1) h)
  simp [simdStep,simdResult,live,multi,Output.apply,sub,guard]

theorem narrow_scalar {a : Facts} {z : Interval} (found : floatEffect a.base dst op = some e)
    (range : e.range = quietRange f) (missing : ¬ z.Mem (f.nan+1)) :
    floatStep a dst op z = none := by
  have sub : (quietRange f).within z = false := Bool.eq_false_iff.mpr fun h =>
    missing (Interval.weaken (quiet_mem (Produced.alternative f).1) h)
  simp [floatStep,found,range,sub,guard]

end Oath.BIR.Generic.Safety
