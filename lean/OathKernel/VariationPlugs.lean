import OathKernel.Variation

/- A data substitution preserves the leading predicate binders. Even a
   substitution proved using a shared earlier instruction has this property. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 2300000

def PreservesNumber (f : Nat → Nat) (u : Plugs) :=
  ∀ p ∈ u, f p.src = f p.dst

variable {t v : Table} {u : Plugs} {f : Nat → Nat} {pol : Bool} {k i j : Nat}
  {p : Plug} {r : Row} {ω : Relations} {d : Den}

theorem Varies.seed_ok (b : Varies f k pol t v) (num : Numbered t f)
    (h : seed t r = true) : seed v r = true ∧ f r.a = f r.b := by
  simp only [seed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
  rw [(b.types r.d).1,(b.types r.a).1,(b.types r.a).2]
  obtain ⟨w,z,eq,eq',either⟩ := h
  refine ⟨⟨w,z,eq,eq',?_⟩,?_⟩
  · rcases either with ⟨e,g⟩ | ⟨e,g⟩
    · exact .inl ⟨e,b.fresh g⟩
    exact .inr ⟨b.atHead e,g⟩
  rcases either with ⟨e,_⟩ | ⟨e,g⟩
  · exact congrArg f e
  have val := w.1
  rw [num.atHead e,g,num _ (value_lt val)]
  unfold value at val
  cases a : hd t r.d <;> rw [a] at val <;> first | contradiction | rfl

theorem Varies.under (b : Varies f k pol t v) (p : Plug) (n i j l : Nat) :
    OathKernel.under v u p n i j l = OathKernel.under t u p n i j l := by
  apply Bool.eq_iff_iff.mpr
  by_cases a : l = p.v
  · rw [OathKernel.under,OathKernel.under,ite_eq_left a,ite_eq_left a]
  rw [OathKernel.under,OathKernel.under,ite_eq_right a,ite_eq_right a,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,OathKernel.fresh,OathKernel.fresh,b.vars]

theorem Varies.lift (b : Varies f k pol t v) (m : Model ω v d) (num : Numbered t f)
    (prev : PreservesNumber f u) (ok : Correct u d) (h : liftCheck t u p r = true) :
    p.ok d ∧ f p.src = f p.dst := by
  unfold liftCheck at h
  cases a : hd t p.src <;> rw [a] at h <;> try contradiction
  all_goals cases c : hd t p.dst <;> rw [c] at h <;> try contradiction
  all_goals rw [num.atHead a,num.atHead c]
  all_goals try
    refine And.intro (lift_ok (r := r) m ok ?_) rfl
    simp only [liftCheck,b.atHead a,b.atHead c,varyHead,b.under]
    exact h
  rename_i x l y j
  have sub : subAt u p r.c x y = true := (Bool.and_eq_true_iff.mp h).1
  have eq : f x = f y := prev _ (Array.mem_of_getElem? (of_decide_eq_true sub))
  refine ⟨?_,by rw [layerNumber,layerNumber,eq]⟩
  by_cases hit : f y = k+1
  · intro ρ
    rw [m.atHead (b.atHead a),m.atHead (b.atHead c),varyHead,varyHead,eq,
      ite_eq_left hit,ite_eq_left hit]
    cases pol <;> rfl
  apply lift_ok (r := r) m ok
  rw [liftCheck,b.atHead a,b.atHead c,varyHead,varyHead,eq,ite_eq_right hit,ite_eq_right hit]
  exact h

theorem Varies.plug (b : Varies f k pol t v) (m : Model ω v d) (num : Numbered t f)
    (prev : PreservesNumber f u) (ok : Correct u d) (h : plugStep t u r = some p) :
    Correct (u.push p) d ∧ PreservesNumber f (u.push p) := by
  suffices p.ok d ∧ f p.src = f p.dst by
    constructor <;> intro q hq <;> rcases Array.mem_push.mp hq with old|rfl
    · exact ok _ old
    · exact this.1
    · exact prev _ old
    exact this.2
  unfold plugStep at h
  split at h
  · split at h <;> try contradiction
    rename_i seedOk
    cases h
    obtain ⟨a,c⟩ := b.seed_ok num seedOk
    exact ⟨OathKernel.seed_ok m a,c⟩
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i good
  cases h
  exact b.lift m num prev ok good

end OathKernel
