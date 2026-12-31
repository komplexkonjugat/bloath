import OathKernel.RelocatePlugs

/- Nullary and unary instructions. The fifth field of a computation
   denotes a proof of substitution only in the nonempty fold case. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000

variable {m : Maps} {t v : Table} {u w : Plugs} {p q : Fact}
    {i j k n x y a z l r : Nat} {row : Row}

theorem move_split (b : Renames m.node t v) (s : Memorized t m u w)
    (h : splitFold t u n x z a i l r y = true) :
    splitFold v w (m.sub.atIndex n) (m.node.atIndex x) (m.node.atIndex z)
      (m.node.atIndex a) i (m.node.atIndex l) (m.node.atIndex r) (m.node.atIndex y) = true := by
  unfold splitFold at h
  split at h
  · contradiction
  next p hp =>
    cases ha : hd t p.arg <;> rw [ha] at h <;> try contradiction
    rename_i c d
    dsimp only at h
    cases hd' : hd t d <;> rw [hd'] at h <;> try contradiction
    obtain ⟨e,f,g,j,L,R⟩ := of_decide_eq_true h
    simp only [splitFold,Saved.get s hp,Plug.rename,b.atHead ha,Head.rename,b.atHead hd']
    exact decide_eq_true ⟨congrArg _ e,congrArg _ f,g,congrArg _ j,b.atHead L,b.atHead R⟩

theorem move_compute (b : Renames m.node t v) (s : Memorized t m u w)
    (h : compute t u n i = true) :
    ∃ k : Place, compute v w ((k.address m).atIndex n) (m.node.atIndex i) = true := by
  unfold compute at h
  cases hi : hd t i <;> rw [hi] at h <;> try contradiction
  rename_i a c
  dsimp only at h
  cases ha : hd t a <;> rw [ha] at h <;> try contradiction
  all_goals dsimp only at h
  case' left l => cases hl : hd t l <;> rw [hl] at h <;> try contradiction
  case' right l => cases hl : hd t l <;> rw [hl] at h <;> try contradiction
  case' sel l z e => cases hl : hd t l <;> rw [hl] at h <;> try contradiction
  case' fold l z e j => cases hl : hd t l <;> rw [hl] at h <;> try contradiction
  all_goals
    simp only [compute,b.atHead hi,b.atHead ha,b.atHead hl,Head.rename]
    first | exact ⟨.sub,move_split b s h⟩
          | exact ⟨.literal,decide_eq_true ⟨(of_decide_eq_true h).1,congrArg _ (of_decide_eq_true h).2⟩⟩

def Ordered (t : Table) := ∀ i, before i (hd t i)

theorem move_defines {g : IndexMap} (b : Renames g t v) (order : Ordered t)
    (h : defines t i = true) : defines v (g.atIndex i) = true := by
  unfold defines at h
  cases hi : hd t i <;> rw [hi] at h <;> try contradiction
  rename_i c j
  dsimp only at h
  cases hc : hd t c <;> rw [hc] at h <;> try contradiction
  rename_i x l
  dsimp only at h
  cases hx : hd t x <;> rw [hx] at h <;> try contradiction
  rename_i f e
  dsimp only at h
  cases hf : hd t f <;> rw [hf] at h <;> try contradiction
  rename_i a p
  dsimp only at h
  cases ha : hd t a <;> rw [ha] at h <;> try contradiction
  have lt := order f
  rw [hf,before] at lt
  have bound := Nat.lt_trans lt.2 (head_lt hf (by intro; contradiction))
  obtain ⟨eq,u,q,abs⟩ := of_decide_eq_true h
  simp only [defines,b.atHead hi,b.atHead hc,b.atHead hx,b.atHead hf,b.atHead ha,Head.rename]
  exact decide_eq_true ⟨eq,b.atHead u,b.atHead q,b.absent bound abs⟩

def nullFields (e : Place) : Fields := {a := .node,b := .node,e := e}
def oneFields (e f : Place) : Fields := {a := .node,b := .node,c := .fact,e := e,f := f}
def twoFields (e f : Place) : Fields :=
  {a := .node,b := .node,c := .fact,d := .fact,e := e,f := f}

theorem move_nullary (b : Renames m.node t v) (s : Memorized t m u w) (order : Ordered t)
    (h : nullary t u row = true) :
    ∃ e, nullary v w ((nullFields e).move m row) = true := by
  unfold nullary at h
  split at h <;> try contradiction
  all_goals
    rename_i op
    simp only [nullary,nullFields,Fields.move,Place.address,IndexMap.same,op]
  · obtain ⟨e,f⟩ := of_decide_eq_true h
    exact ⟨.literal,decide_eq_true ⟨congrArg _ e,f⟩⟩
  · obtain ⟨e,f⟩ := of_decide_eq_true h
    exact ⟨.literal,decide_eq_true ⟨b.atHead e,f⟩⟩
  · obtain ⟨e,f⟩ := of_decide_eq_true h
    exact ⟨.literal,decide_eq_true ⟨b.atHead e,f⟩⟩
  · cases e : hd t row.b <;> rw [e] at h <;> try contradiction
    simp only [b.atHead e, Head.rename]
    exact ⟨.literal,decide_eq_true ⟨congrArg _ (of_decide_eq_true h).1,(of_decide_eq_true h).2⟩⟩
  · cases e : hd t row.a <;> rw [e] at h <;> try contradiction
    rename_i a d
    dsimp only at h
    cases j : hd t d <;> rw [j] at h <;> try contradiction
    simp only [b.atHead e, Head.rename,b.atHead j]
    obtain ⟨x,y,z⟩ := of_decide_eq_true h
    exact ⟨.literal,decide_eq_true ⟨b.atHead x,b.atHead y,z⟩⟩
  · exact move_compute b s h
  · cases e : hd t row.a <;> rw [e] at h <;> try contradiction
    simp only [b.atHead e, Head.rename]
    obtain ⟨x,y⟩ := of_decide_eq_true h
    exact ⟨.literal,decide_eq_true ⟨x.imp (congrArg _) (congrArg _),y⟩⟩
  · cases e : hd t row.b <;> rw [e] at h <;> try contradiction
    simp only [b.atHead e, Head.rename]
    obtain ⟨x,y⟩ := of_decide_eq_true h
    exact ⟨.literal,decide_eq_true ⟨x.imp (congrArg _) (congrArg _),y⟩⟩
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨.literal,Bool.and_eq_true_iff.mpr ⟨move_defines b order x,y⟩⟩

theorem move_unary (b : Renames m.node t v) (s : Memorized t m u w)
    (lt : p.a < t.size ∧ p.b < t.size) (h : unary t u row p = true) :
    ∃ e f, unary v w ((oneFields e f).move m row) (p.rename m.node) = true := by
  unfold unary at h
  split at h <;> try contradiction
  all_goals
    rename_i op
    simp only [unary,oneFields,Fields.move,Place.address,Fact.rename,IndexMap.same,op]
  · obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,b.atHead c,b.fresh lt.1 d,e⟩⟩
  · split at h <;> try contradiction
    rename_i k j
    refine ⟨.sub,.literal,?_⟩
    simp only [Saved.get s j,Plug.rename]
    obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨congrArg _ a,b.atHead c,congrArg _ d,e⟩
  · split at h <;> try contradiction
    rename_i k j
    refine ⟨.sub,.literal,?_⟩
    simp only [Saved.get s j,Plug.rename]
    obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨congrArg _ a,b.atHead c,congrArg _ d,e⟩
  · obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨b.atHead a,congrArg _ c,b.fresh lt.2 d,e⟩⟩
  · obtain ⟨a,c,e⟩ := of_decide_eq_true h
    exact ⟨.node,.literal,decide_eq_true ⟨b.atHead a,b.atHead c,e⟩⟩
  · cases j : hd t p.b <;> rw [j] at h <;> try contradiction
    simp only [b.atHead j,Head.rename]
    obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,b.atHead c,d,e⟩⟩
  · cases j : u[row.e]? <;> rw [j] at h <;> try contradiction
    cases k : u[row.f]? <;> rw [k] at h <;> try contradiction
    refine ⟨.sub,.sub,?_⟩
    simp only [Saved.get s j,Saved.get s k,Plug.rename]
    obtain ⟨a,c,d,e,f,g⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨congrArg _ a,congrArg _ c,congrArg _ d,congrArg _ e,f,congrArg _ g⟩
  · cases j : u[row.e]? <;> rw [j] at h <;> try contradiction
    cases k : u[row.f]? <;> rw [k] at h <;> try contradiction
    refine ⟨.sub,.sub,?_⟩
    simp only [Saved.get s j,Saved.get s k,Plug.rename]
    obtain ⟨a,c,d,e,f⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨congrArg _ a,b.atHead c,b.atHead d,congrArg _ e,f⟩
  · obtain ⟨a,c,d⟩ := of_decide_eq_true h
    exact ⟨.literal,.literal,decide_eq_true ⟨congrArg _ a,b.atHead c,d⟩⟩
  obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
  exact ⟨.literal,.literal,decide_eq_true ⟨b.atHead a,congrArg _ c,b.absent lt.2 d,e⟩⟩

end OathKernel
