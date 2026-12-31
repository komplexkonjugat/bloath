import OathKernel.RelocateFacts

/- Binary rules, including the three substitution references used by
   induction. Consumer permissions and their bit positions stay fixed. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

variable {m : Maps} {t v : Table} {u w : Plugs} {p q : Fact}
    {g : Grants} {x y : Facts} {r : Row}

def inductionFields : Fields :=
  {a := .sub,b := .node,c := .fact,d := .fact,e := .sub,f := .sub}

theorem move_induction (b : Renames m.node t v) (s : Memorized t m u w)
    (lt : r.b < t.size) (h : inductionTest t u r p q = true) :
    inductionTest v w (inductionFields.move m r) (p.rename m.node) (q.rename m.node) = true := by
  unfold inductionTest at h
  cases a : u[r.a]? <;> rw [a] at h <;> try contradiction
  cases e : u[r.e]? <;> rw [e] at h <;> try contradiction
  cases f : u[r.f]? <;> rw [f] at h <;> try contradiction
  rename_i right base step
  dsimp only at h
  cases l : hd t step.arg <;> rw [l] at h <;> try contradiction
  cases d : hd t right.arg <;> rw [d] at h <;> try contradiction
  simp only [inductionTest,inductionFields,Fields.move,Place.address,Saved.get s a,
    Saved.get s e,Saved.get s f,Plug.rename,Fact.rename,b.atHead l,b.atHead d,Head.rename]
  obtain ⟨A,B,C,D,E,F,G,H,I,J,L,M,N,O⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨b.atHead A,b.atHead B,b.atHead C,congrArg _ D,E,
    b.fresh lt F,G,H,congrArg _ I,congrArg _ J,congrArg _ L,congrArg _ M,b.atHead N,congrArg _ O⟩

theorem move_binary (b : Renames m.node t v) (s : Memorized t m u w)
    (h : binary t u r p q = true) :
    ∃ e f, binary v w ((twoFields e f).move m r) (p.rename m.node) (q.rename m.node) = true := by
  unfold binary at h
  split at h <;> try contradiction
  all_goals
    rename_i op
    simp only [binary,twoFields,Fields.move,Place.address,Fact.rename,IndexMap.same,op]
  · obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,congrArg _ c,congrArg _ d,e⟩⟩
  · obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,congrArg _ c,b.atHead d,e⟩⟩
  · obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨b.atHead a,congrArg _ c,congrArg _ d,e⟩⟩
  · obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,congrArg _ c,b.atHead d,e⟩⟩
  · cases j : hd t p.b <;> rw [j] at h <;> try contradiction
    cases k : hd t q.b <;> rw [k] at h <;> try contradiction
    simp only [b.atHead j,b.atHead k,Head.rename]
    obtain ⟨a,c,d,e,f⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,congrArg _ c,congrArg _ d,b.atHead e,f⟩⟩
  · unfold transport at h
    cases j : u[r.e]? <;> rw [j] at h <;> try contradiction
    cases k : u[r.f]? <;> rw [k] at h <;> try contradiction
    refine ⟨.sub,.sub,?_⟩
    simp only [transport,Saved.get s j,Saved.get s k,Plug.rename]
    obtain ⟨a,c,d,e,f,l,z⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨congrArg _ a,congrArg _ c,b.atHead d,congrArg _ e,congrArg _ f,
      congrArg _ l,z⟩
  cases j : hd t p.b <;> rw [j] at h <;> try contradiction
  cases k : hd t q.b <;> rw [k] at h <;> try contradiction
  cases l : hd t r.b <;> rw [l] at h <;> try contradiction
  simp only [b.atHead j,b.atHead k,b.atHead l,Head.rename]
  obtain ⟨a,c,d,e,f⟩ := of_decide_eq_true h
  exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,congrArg _ c,b.atHead d,b.atHead e,f⟩⟩

def FixedGrants (a : IndexMap) (g : Grants) :=
  ∀ c ∈ g, a.atIndex c.statement = c.statement

theorem move_infer (b : Renames m.node t v) (order : Ordered t) (keep : FixedGrants m.node g)
    (s : Memorized t m u w) (z : Derived t m x y)
    (h : infer t g u x r = some p) (lt : p.b < t.size) :
    ∃ j : Fields, infer v g w y (j.move m r) = some (p.rename m.node) := by
  unfold infer at h
  split at h
  next op =>
    split at h <;> try contradiction
    rename_i a ha
    split at h <;> try contradiction
    rename_i ok
    cases h
    have addr := keep a (Array.mem_of_getElem? ha)
    have e : m.node.atIndex r.b = a.statement := (congrArg _ ok.2.1).trans addr
    refine ⟨nullFields .literal,?_⟩
    simp only [infer,nullFields,Fields.move,Place.address,IndexMap.same,Fact.rename,id_eq,op,
      ite_true,ha,b.atHead ok.1,Head.rename,e,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,and_self]
  next no =>
    split at h
    next low =>
      split at h <;> try contradiction
      rename_i ok
      cases h
      obtain ⟨e,good⟩ := move_nullary b s order ok.2.2.2
      refine ⟨nullFields e,?_⟩
      unfold infer
      rw [ite_eq_right (show ((nullFields e).move m r).op ≠ 32 from no),
        ite_eq_left (show ((nullFields e).move m r).op < 48 from low)]
      exact ite_eq_left ⟨ok.1,ok.2.1,ok.2.2.1,good⟩
    next high =>
      split at h <;> try contradiction
      rename_i f look
      split at h
      next one =>
        split at h <;> try contradiction
        rename_i ok
        cases h
        obtain ⟨d,e,good⟩ := move_unary b s (Saved.valid z look) ok.2
        let R := (oneFields d e).move m r
        refine ⟨oneFields d e,?_⟩
        unfold infer
        rw [ite_eq_right (show R.op ≠ 32 from no),ite_eq_right (show ¬R.op < 48 from high),
          show y[R.c]? = some (f.rename m.node) from Saved.get z look]
        dsimp only
        rw [ite_eq_left (show R.op < 64 from one)]
        exact ite_eq_left ⟨ok.1,good⟩
      next two =>
        split at h <;> try contradiction
        rename_i q look'
        split at h
        next tag =>
          split at h <;> try contradiction
          rename_i ok
          cases h
          let R := inductionFields.move m r
          refine ⟨inductionFields,?_⟩
          unfold infer
          rw [ite_eq_right (show R.op ≠ 32 from no),ite_eq_right (show ¬R.op < 48 from high),
            show y[R.c]? = some (f.rename m.node) from Saved.get z look]
          dsimp only
          rw [ite_eq_right (show ¬R.op < 64 from two),
            show y[R.d]? = some (q.rename m.node) from Saved.get z look']
          dsimp only
          rw [ite_eq_left (show R.op = 70 from tag)]
          exact ite_eq_left (move_induction b s lt ok)
        next other =>
          split at h <;> try contradiction
          rename_i ok
          cases h
          obtain ⟨d,e,good⟩ := move_binary b s ok
          let R := (twoFields d e).move m r
          refine ⟨twoFields d e,?_⟩
          unfold infer
          rw [ite_eq_right (show R.op ≠ 32 from no),ite_eq_right (show ¬R.op < 48 from high),
            show y[R.c]? = some (f.rename m.node) from Saved.get z look]
          dsimp only
          rw [ite_eq_right (show ¬R.op < 64 from two),
            show y[R.d]? = some (q.rename m.node) from Saved.get z look']
          dsimp only
          rw [ite_eq_right (show R.op ≠ 70 from other)]
          exact ite_eq_left good

end OathKernel
