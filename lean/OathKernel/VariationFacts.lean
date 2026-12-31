import OathKernel.VariationPlugs

/- A variation cannot change a computation or the defining biconditional
   provided by comprehension. The immediate body of the latter is universal. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000

variable {t v : Table} {u : Plugs} {f : Nat → Nat} {pol : Bool} {k i j : Nat}
  {p q : Fact} {r : Row} {ω : Relations} {d : Den}

theorem Varies.split_ok {n x z a l e y : Nat} (b : Varies f k pol t v)
    (h : splitFold t u n x z a i l e y = true) : splitFold v u n x z a i l e y = true := by
  unfold splitFold at h
  split at h <;> try contradiction
  rename_i w lookup
  cases a' : hd t w.arg <;> rw [a'] at h <;> try contradiction
  rename_i c rest
  dsimp only at h
  cases z' : hd t rest <;> rw [z'] at h <;> try contradiction
  simp only [splitFold,lookup,b.atHead a',varyHead,b.atHead z']
  obtain ⟨A,B,C,D,L,R⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨A,B,C,D,b.atHead L,b.atHead R⟩

theorem Varies.compute_ok (b : Varies f k pol t v)
    (h : compute t u j i = true) : compute v u j i = true := by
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
    simp only [compute,b.atHead hi,b.atHead ha,b.atHead hl,varyHead]
    first | exact h | exact b.split_ok h

theorem Varies.defines_ok (b : Varies f k pol t v) (num : Numbered t f)
    (h : defines t i = true) : defines v i = true := by
  unfold defines at h
  cases hi : hd t i <;> rw [hi] at h <;> try contradiction
  rename_i c j
  dsimp only at h
  cases hc : hd t c <;> rw [hc] at h <;> try contradiction
  rename_i x l
  dsimp only at h
  cases hx : hd t x <;> rw [hx] at h <;> try contradiction
  rename_i a e
  dsimp only at h
  cases ha : hd t a <;> rw [ha] at h <;> try contradiction
  rename_i z p
  dsimp only at h
  cases hz : hd t z <;> rw [hz] at h <;> try contradiction
  obtain ⟨eq,u,q,abs⟩ := of_decide_eq_true h
  have zero : f c = 0 := num.atHead hc
  simp only [defines,b.atHead hi,b.atHead hc,b.atHead hx,b.atHead ha,b.atHead hz,
    varyHead,zero,Nat.zero_ne_add_one,ite_false]
  exact decide_eq_true ⟨eq,b.atHead u,b.atHead q,b.absent abs⟩

theorem Varies.null_ok (b : Varies f k pol t v) (num : Numbered t f)
    (h : nullary t u r = true) : nullary v u r = true := by
  unfold nullary at h
  split at h <;> try contradiction
  all_goals
    rename_i op
    simp only [nullary,op]
  · exact h
  · obtain ⟨e,j⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨b.atHead e,j⟩
  · obtain ⟨e,j⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨b.atHead e,j⟩
  · cases e : hd t r.b <;> rw [e] at h <;> try contradiction
    rw [b.atHead e]; exact h
  · cases e : hd t r.a <;> rw [e] at h <;> try contradiction
    rename_i a z
    dsimp only at h
    cases j : hd t z <;> rw [j] at h <;> try contradiction
    simp only [b.atHead e,varyHead,b.atHead j]
    obtain ⟨x,y,l⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨b.atHead x,b.atHead y,l⟩
  · exact b.compute_ok h
  · cases e : hd t r.a <;> rw [e] at h <;> try contradiction
    rw [b.atHead e]; exact h
  · cases e : hd t r.b <;> rw [e] at h <;> try contradiction
    rw [b.atHead e]; exact h
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨b.defines_ok num x,y⟩

def charged (f : Nat → Nat) (pol : Bool) (r : Row) : Nat :=
  if pol then (if r.op = 57 then f r.a else 0)
  else (if r.op = 56 then f r.b else 0)

theorem Numbered.key (num : Numbered t f) {c : Nat} (e : hd t i = .hide c j)
    (hit : f c = k+1) : f i = k+2 := by
  rw [num.atHead e,layerNumber,hit,ite_eq_right (Nat.succ_ne_zero _)]

theorem Varies.one_ok (b : Varies f k pol t v) (num : Numbered t f)
    (m : Model ω v d) (sub : Correct u d) (prev : p.holds d)
    (spare : charged f pol r ≠ k+2) (h : unary t u r p = true) : Entails d r.a r.b := by
  unfold unary at h
  split at h <;> try contradiction
  all_goals rename_i op
  · apply unary_sound m sub prev
    simp only [unary,op]
    obtain ⟨a,c,e,j⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,b.atHead c,b.fresh e,j⟩
  · apply unary_sound m sub prev
    split at h <;> try contradiction
    rename_i z eq
    simp only [unary,op,eq]
    obtain ⟨a,c,d',j⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,b.atHead c,d',j⟩
  · apply unary_sound m sub prev
    split at h <;> try contradiction
    rename_i z eq
    simp only [unary,op,eq]
    obtain ⟨a,c,d',j⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,b.atHead c,d',j⟩
  · apply unary_sound m sub prev
    simp only [unary,op]
    obtain ⟨a,c,e,j⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨b.atHead a,c,b.fresh e,j⟩
  · apply unary_sound m sub prev
    simp only [unary,op]
    obtain ⟨a,c,j⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨b.atHead a,b.atHead c,j⟩
  · apply unary_sound m sub prev
    cases j : hd t p.b <;> rw [j] at h <;> try contradiction
    simp only [unary,op,b.atHead j,varyHead]
    obtain ⟨a,c,e⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,b.atHead c,e⟩
  · apply unary_sound m sub prev
    rw [unary,op]; exact h
  · apply unary_sound m sub prev
    cases j : u[r.e]? <;> rw [j] at h <;> try contradiction
    cases l : u[r.f]? <;> rw [l] at h <;> try contradiction
    simp only [unary,op,j,l]
    obtain ⟨a,c,e,z⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨a,b.atHead c,b.atHead e,z⟩
  · obtain ⟨a,c,e⟩ := of_decide_eq_true h
    by_cases hit : f p.b = k+1
    · cases pol
      · exact False.elim (spare (by simp [charged,op,num.key c hit]))
      intro ρ _
      rw [m.atHead (b.atHead c),varyHead,ite_eq_left hit]
      exact True.intro
    apply unary_sound m sub prev
    simp only [unary,op]
    exact decide_eq_true ⟨a,by rw [b.atHead c,varyHead,ite_eq_right hit],e⟩
  obtain ⟨a,c,e,z⟩ := of_decide_eq_true h
  by_cases hit : f p.a = k+1
  · cases pol
    · intro ρ x
      rw [m.atHead (b.atHead a),varyHead,ite_eq_left hit] at x
      exact False.elim x
    exact False.elim (spare (by simp [charged,op,num.key a hit]))
  apply unary_sound m sub prev
  simp only [unary,op]
  exact decide_eq_true ⟨by rw [b.atHead a,varyHead,ite_eq_right hit],c,b.absent e,z⟩

end OathKernel
