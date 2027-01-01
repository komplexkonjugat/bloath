import OathKernel.Native.Wire

/- A smaller budget can stop expansion early. It cannot change the
   expanded streams and thereby select a cheaper graph. -/
namespace OathKernel.Native
open GraphCheck Codec

set_option backward.match.sparseCases false

variable {v : Version} {budget other : Nat} {s : Scan} {x y z : Streams}

private theorem schedule_cap {c : Command} {t : Token} {next : Scan}
    (le : budget ≤ workCap) (h : schedule budget s c t = some next) :
    schedule workCap s c t = some next := by
  cases c <;> cases t <;> try exact h
  case row.raw bs =>
    cases bs with
    | nil => exact h
    | cons _ rest => cases rest <;> exact h
  -- Only module and payload headers test the running charge.
  all_goals
    simp only [schedule] at h ⊢
    obtain ⟨a,read,h⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨a,read,?_⟩
    split at h
    · contradiction
    next ok =>
      refine (ite_eq_right ?_).trans h
      rintro (bad|bad|over)
      · exact ok (.inl bad)
      · exact ok (.inr (.inl bad))
      exact ok (.inr (.inr (Nat.lt_of_le_of_lt le over)))

private theorem trace_cap {f g : Format} {n : Nat} {b : Bill}
    (h : Trace v budget f g n s x y b) : Trace v workCap f g n s x y b := by
  have le := h.room.2.1
  induction h with
  | done stop room =>
    obtain ⟨_,_,a,b,c,d,e,t⟩ := room
    exact .done stop ⟨by decide,Nat.le_refl _,a,b,c,d,e,Nat.le_trans t le⟩
  | step atHead fit move _ ih =>
    obtain ⟨next,run,eq⟩ := Option.map_eq_some_iff.mp move
    exact .step atHead fit (Option.map_eq_some_iff.mpr ⟨next,schedule_cap le run,eq⟩) ih

theorem expand_unique (left : expand v budget x = some y) (right : expand v other x = some z) :
    y = z := by
  obtain ⟨_,l,_⟩ := pack_iff.mp (expand_iff.mp left)
  obtain ⟨_,r,_⟩ := pack_iff.mp (expand_iff.mp right)
  have same := ((trace_cap l.swap).execute true empty).symm.trans
    ((trace_cap r.swap).execute true empty)
  exact (Prod.mk.inj (Option.some.inj same)).2

theorem decodeNativeOKP1_unique {raw : Bytes} (left : decodeNativeOKP1 raw budget = some y)
    (right : decodeNativeOKP1 raw other = some z) : y = z := by
  obtain ⟨a,read,l⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨b,read',r⟩ := Option.bind_eq_some_iff.mp right
  rw [← Option.some.inj (read.symm.trans read')] at r
  unfold expandOKP1 at l r
  split at l <;> rename_i fixed
  · rw [ite_eq_left fixed] at r
    exact Option.some.inj (l.symm.trans r)
  rw [ite_eq_right fixed] at r
  split at l
  next c => rw [ite_eq_left c] at r; exact expand_unique l r
  next c =>
    rw [ite_eq_right c] at r
    split at l
    next d => rw [ite_eq_left d] at r; exact expand_unique l r
    contradiction

theorem refuse {α : Type} {result : Option α} (deny : ∀ a, result = some a → False) :
    result = none := by
  cases eq : result with
  | none => rfl
  | some a => exact (deny a eq).elim

theorem short_graph_refused {e : Evidence}
    (checked : checkGraph budget x.1 x.2 = some e) :
    checkGraph (e.state.batch.ticks - 1) x.1 x.2 = none := by
  apply refuse
  intro f low
  have eq := (GraphCheck.literal_binding checked low).mpr ⟨rfl,rfl⟩
  subst f
  have cost := (graph_sound low).2.2.1
  cases h : e.state.batch.ticks with
  | zero => rw [h] at low; contradiction
  | succ n => rw [h] at cost; exact Nat.not_succ_le_self n cost

end OathKernel.Native
