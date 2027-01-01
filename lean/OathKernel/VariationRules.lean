import OathKernel.VariationFacts

/- Proofs that omit an introduction (respectively elimination) at the
   chosen layer remain sound when that layer is false (respectively true). -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000

variable {t v : Table} {u : Plugs} {f : Nat → Nat} {pol : Bool} {k i j : Nat}
  {p q : Fact} {r : Row} {ω : Relations} {d : Den} {g : Grants} {x : Facts}
  {o w : Book} {rs : List Row}

theorem Varies.induct_ok (b : Varies f k pol t v)
    (h : inductionTest t u r p q = true) : inductionTest v u r p q = true := by
  unfold inductionTest at h
  cases a : u[r.a]? <;> rw [a] at h <;> try contradiction
  cases e : u[r.e]? <;> rw [e] at h <;> try contradiction
  cases y : u[r.f]? <;> rw [y] at h <;> try contradiction
  rename_i right base step
  dsimp only at h
  cases l : hd t step.arg <;> rw [l] at h <;> try contradiction
  cases z : hd t right.arg <;> rw [z] at h <;> try contradiction
  simp only [inductionTest,a,e,y,b.atHead l,b.atHead z,varyHead]
  obtain ⟨A,B,C,D,E,F,G,H,I,J,L,M,N,O⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨b.atHead A,b.atHead B,b.atHead C,D,E,b.fresh F,G,H,I,J,L,M,b.atHead N,O⟩

theorem Varies.two_ok (b : Varies f k pol t v)
    (h : binary t u r p q = true) : binary v u r p q = true := by
  unfold binary at h
  split at h <;> try contradiction
  all_goals
    rename_i op
    simp only [binary,op]
  · exact h
  · obtain ⟨a,c,e,z⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,c,b.atHead e,z⟩
  · obtain ⟨a,c⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨b.atHead a,c⟩
  · obtain ⟨a,c,e,z⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,c,b.atHead e,z⟩
  · cases e : hd t p.b <;> rw [e] at h <;> try contradiction
    cases z : hd t q.b <;> rw [z] at h <;> try contradiction
    simp only [b.atHead e,b.atHead z,varyHead]
    obtain ⟨a,c,l,y,m⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,c,l,b.atHead y,m⟩
  · unfold transport at h
    cases e : u[r.e]? <;> rw [e] at h <;> try contradiction
    cases z : u[r.f]? <;> rw [z] at h <;> try contradiction
    simp only [transport,e,z]
    obtain ⟨a,c,l,y⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,c,b.atHead l,y⟩
  cases e : hd t p.b <;> rw [e] at h <;> try contradiction
  cases z : hd t q.b <;> rw [z] at h <;> try contradiction
  cases y : hd t r.b <;> rw [y] at h <;> try contradiction
  simp only [b.atHead e,b.atHead z,b.atHead y,varyHead]
  obtain ⟨a,c,l,n,m⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨a,c,b.atHead l,b.atHead n,m⟩

theorem Varies.inferred (b : Varies f k pol t v) (num : Numbered t f)
    (m : Model ω v d) (size : g.size ≤ 64) (sub : Correct u d) (prev : Ledger d g x)
    (spare : charged f pol r ≠ k+2) (h : infer t g u x r = some p) : Justified d g p := by
  unfold infer at h
  split at h
  next op =>
    split at h <;> try contradiction
    rename_i perm eq
    split at h <;> try contradiction
    rename_i good
    cases h
    apply infer_sound (r := r) m size sub prev
    rw [infer,ite_eq_left op,eq]
    exact ite_eq_left ⟨b.atHead good.1,good.2⟩
  split at h
  · split at h <;> try contradiction
    rename_i ok
    cases h
    exact ⟨show 0 < 2 ^ 64 by decide,fun j e => False.elim (by rw [hit_zero] at e; contradiction),
      fun _ => nullary_sound m sub (b.null_ok num ok.2.2.2)⟩
  split at h <;> try contradiction
  rename_i a ha
  have l := prev.get ha
  split at h
  · split at h <;> try contradiction
    rename_i ok
    cases h
    exact ⟨l.size,l.authorized,
      fun req => b.one_ok num m sub (l.derivation req) spare ok.2⟩
  split at h <;> try contradiction
  rename_i c hc
  split at h
  · split at h <;> try contradiction
    rename_i ok
    cases h
    exact l.join (prev.get hc) (fun u w => induction_sound m sub u w (b.induct_ok ok))
  split at h <;> try contradiction
  rename_i ok
  cases h
  exact l.join (prev.get hc) (fun u w => binary_sound m sub u w (b.two_ok ok))

structure Records (f : Nat → Nat) (d : Den) (g : Grants) (w : Book) : Prop where
  sub : Correct w.plugs d
  prev : PreservesNumber f w.plugs
  facts : Ledger d g w.facts

theorem Varies.submit_ok (b : Varies f k pol t v) (num : Numbered t f)
    (m : Model ω v d) (size : g.size ≤ 64) (prev : Records f d g o)
    (spare : charged f pol r ≠ k+2) (h : submit t g o r = some w) : Records f d g w := by
  unfold submit at h
  split at h
  · split at h <;> try contradiction
    rename_i p lookup
    cases h
    obtain ⟨x,y⟩ := b.plug m num prev.prev prev.sub lookup
    exact ⟨x,y,prev.facts⟩
  split at h <;> try contradiction
  rename_i p hp
  split at h <;> try contradiction
  cases h
  refine ⟨prev.sub,prev.prev,?_⟩
  intro q hq
  rcases Array.mem_push.mp hq with old|rfl
  · exact prev.facts _ old
  exact b.inferred num m size prev.sub prev.facts spare hp

theorem Varies.block_ok (b : Varies f k pol t v) (num : Numbered t f)
    (m : Model ω v d) (size : g.size ≤ 64) (prev : Records f d g o)
    (spare : k+2 ∉ rs.map (charged f pol))
    (h : rs.foldlM (submit t g) o = some w) : Records f d g w := by
  induction rs generalizing o with
  | nil => cases h; exact prev
  | cons r rs ih =>
    rw [List.foldlM_cons] at h
    cases step : submit t g o r with
    | none => rw [step] at h; contradiction
    | some next =>
      rw [step] at h
      simp only [List.map_cons,List.mem_cons,not_or] at spare
      exact ih (b.submit_ok num m size prev (Ne.symm spare.1) step) spare.2 h

theorem Varies.conclusion (b : Varies f k pol t v) (num : Numbered t f)
    (m : Model ω v d) (size : g.size ≤ 64) (spare : k+2 ∉ rs.map (charged f pol))
    (h : rs.foldlM (submit t g) {} = some w)
    (lookup : w.facts[i]? = some ⟨j,l,0⟩) : Entails d j l := by
  have start : Records f d g {} :=
    ⟨(empty_sound d g).plugs,fun _ e => False.elim (by simp at e),(empty_sound d g).ledger⟩
  have fact := (b.block_ok num m size start spare h).facts.get lookup
  apply fact.derivation
  intro n _ e
  rw [hit_zero] at e
  contradiction

end OathKernel
