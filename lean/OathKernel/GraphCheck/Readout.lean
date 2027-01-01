import OathKernel.GraphCheck.Support

/- The same provider assignment and denotation are used by every import.
   The checker reports residual leaves. It never asserts that they hold. -/
namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 850000

def Realized (r : Registry) (root : Nat) (η : Relations) :=
  ∃ b, Model η r.dict b ∧ ∀ a ∈ support r.net root, ∀ ρ, (b a.statementRef ρ).2

def Holds (r : Registry) (root : Nat) (η : Relations) :=
  ∀ a ∈ support r.net root, ∃ x g,
    r.net[a.frame]? = some x ∧ load x.frame.publicRows = some x.req ∧
    x.req.grants[a.slot]? = some g ∧ x.source a.slot = 0 ∧
    x.identity g = a.subject ∧ x.form g = a.statementRef ∧
    ∀ ρ, (semantics x.frame.publicRows η g.statement ρ).2

variable {d : Table} {n : Net} {r : Registry} {η : Relations} {b : Den}
  {i j k root : Nat} {x y : Vertex} {g : Grant}

theorem Certified.read (cert : Certified d n i x) (m : Model η d b)
    (l : k < x.req.nodes.size) :
    b (ref x.frame.names k) = semantics x.frame.publicRows η k :=
  cert.embed.read (semantics_model cert.good.loaded η).1 m l

theorem Certified.statement (cert : Certified d n i x) (m : Model η d b)
    (e : x.req.grants[k]? = some g) :
    b (x.form g) = semantics x.frame.publicRows η g.statement :=
  cert.read m (formula_lt ((load_total cert.good.loaded).1.valid g (Array.mem_of_getElem? e)).1)

theorem realized_iff (ok : r.OK) (lt : root < r.net.size) :
    Realized r root η ↔ Holds r root η := by
  constructor
  · rintro ⟨b,m,ext⟩ a mem
    obtain ⟨v,g,_,e,l,_,s,u,t⟩ := (support_exact ok lt).mp mem
    have c := ok.2 _ _ e
    refine ⟨v,g,e,c.good.loaded,l,s,u,t,fun ρ => ?_⟩
    rw [← c.statement m l,t]
    exact ext _ mem _
  intro h
  obtain ⟨b,m⟩ := ok.1.2 η
  refine ⟨b,m,fun a mem ρ => ?_⟩
  obtain ⟨x,g,e,_,l,_,_,t,truth⟩ := h _ mem
  rw [← t,(ok.2 _ _ e).statement m l]
  exact truth _

theorem Certified.truth (cert : Certified d n i x) (m : Model η d b)
    (top : hd x.req.nodes x.req.domain = .top) (ρ : Env) : (b x.input ρ).2 := by
  have lt := formula_lt (load_total cert.good.loaded).1.domain
  rw [Vertex.input,cert.read m lt,(semantics_model cert.good.loaded η).1.atHead top]
  exact True.intro

theorem Certified.valid (cert : Certified d n i x) (m : Model η d b)
    (e : ∀ k g, hit x.used k = true → x.req.grants[k]? = some g →
      ∀ ρ, (b (x.form g) ρ).2) : Entails b x.input x.out := by
  have sc := (load_total cert.good.loaded).1
  intro ρ a
  rw [Vertex.input,cert.read m (formula_lt sc.domain)] at a
  rw [Vertex.out,cert.read m (formula_lt sc.observation)]
  refine cert.good.checked.entails η _ (semantics_model cert.good.loaded η).1 ?_ ρ a
  intro k g u v σ
  rw [← cert.statement m v]
  exact e k g u v σ

theorem by_exports (ok : r.OK) (lt : root < r.net.size) (m : Model η r.dict b)
    (ext : ∀ a ∈ support r.net root, ∀ ρ, (b a.statementRef ρ).2)
    (e : r.net[i]? = some x) (use : Needed r.net root i) : Entails b x.input x.out := by
  suffices ∀ k i x, i < k → r.net[i]? = some x → Needed r.net root i →
      Entails b x.input x.out from this _ _ x (Nat.lt_succ_self _) e use
  intro k
  induction k with
  | zero => intro i _ h; exact (Nat.not_lt_zero i h).elim
  | succ k ih =>
    intro i v less p demand
    have cert := ok.2 _ _ p
    apply cert.valid m
    intro slot g h l ρ
    cases target : v.source slot with
    | zero =>
      have ex : Exposed r.net root (leaf i slot v g) :=
        ⟨v,g,demand,p,l,h,target,rfl,rfl⟩
      exact ext _ ((support_exact ok lt).mpr ex) ρ
    | succ j =>
      obtain ⟨earlier,w,pos,_,top,_,link⟩ := cert.earlier _ _ _ l target
      have next := ih j w (Nat.lt_of_lt_of_le earlier (Nat.le_of_lt_succ less)) pos
        (.via demand ⟨v,slot,g,p,l,h,target⟩)
      rw [← link]
      exact next ρ ((ok.2 _ _ pos).truth m top ρ)

theorem root_claim (ok : r.OK) (last : r.net[root]? = some x)
    (common : Realized r root η) : Claim x.frame.publicRows η := by
  obtain ⟨b,m,ext⟩ := common
  have cert := ok.2 _ _ last
  have sc := (load_total cert.good.loaded).1
  have proof := by_exports ok (Array.getElem?_eq_some_iff.mp last).1 m ext last .here
  obtain ⟨_,q,e,s,t,_⟩ := semantics_model cert.good.loaded η
  simp only [Claim,e,Option.getD_some,s,t]
  intro ρ h
  rw [← cert.read m (formula_lt sc.domain)] at h
  rw [← cert.read m (formula_lt sc.observation)]
  exact proof ρ h

theorem root_closed (ok : r.OK) (last : r.net[root]? = some x)
    (empty : support r.net root = []) (η : Relations) : Claim x.frame.publicRows η := by
  apply root_claim ok last
  obtain ⟨d,m⟩ := ok.1.2 η
  refine ⟨d,m,?_⟩
  rw [empty]
  intro _ e
  contradiction

end OathKernel.GraphCheck
