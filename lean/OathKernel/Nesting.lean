import OathKernel.LowerRows

/- Repeated factorization through a chain of binders. Names may be
   reused. The right end point need only omit the names actually bound. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

inductive Binders (t : Table) (a b : Nat) : Nat → Nat → Prop where
  | start : Binders t a b a 0
  | next {h c n i} : Binders t a b c n → hd t h = .hide c i →
      i < 64 → absent t b i → Binders t a b h (n+1)

variable {pin cert : Bytes} {t v : Table} {rs : List Row} {f : Nat → Nat} {pol : Bool}
    {a b c h n s z i j k l : Nat} {g : Grants} {p : Head} {ω : Relations} {d : Den}

theorem head_mono (read : readNodes t rs = some (v,[])) (e : hd t i = p)
    (good : p ≠ .bad := by intro; contradiction) : hd v i = p := by
  rw [hd,keep_cell read (head_lt e good)]; exact e

theorem Binders.typed (u : Binders t a b h n) (src : formula t a = true) :
    formula t h = true := by
  cases u with
  | start => exact src
  | next _ e => rw [formula,e]

theorem Binders.mono (u : Binders t a b h n) (dst : formula t b = true)
    (read : readNodes t rs = some (v,[])) : Binders v a b h n := by
  induction u with
  | start => exact .start
  | next _ e l x ih =>
    exact .next ih (head_mono read e) l (by rw [absent,fr,keep_cell read (formula_lt dst)]; exact x)

theorem Binders.number (u : Binders t a b h n) (num : Numbered t f) (one : f a = 1) :
    f h = n+1 := by
  induction u with
  | start => exact one
  | next _ e _ _ ih => exact num.key e ih

theorem Binders.varied (u : Binders t a b h n) (num : Numbered t f)
    (one : f a = 1) (lt : k < n)
    (e : Varies f k pol t v) (m : Model ω v d) (ρ : Env) :
    (d h ρ).2 ↔ pol = true := by
  induction u generalizing ρ with
  | start => exact False.elim (Nat.not_lt_zero _ lt)
  | @next h c n i u eq _ _ ih =>
    rw [m.atHead (e.atHead eq),varyHead,u.number num one]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · rw [ite_eq_right (Nat.ne_of_gt (Nat.succ_lt_succ l))]
      change (∃ r, (d c (bindRel ρ i r)).2) ↔ _
      exact ⟨fun ⟨r,h⟩ => (ih l _).mp h,fun p => ⟨ρ.2 i,(ih l _).mpr p⟩⟩
    rw [ite_eq_left rfl]
    cases pol <;> simp [meaning]

def introduceRow (a h i j : Nat) : Row := {op := 56,a := a,b := h,c := j,e := i}

theorem Derives.introduce (u : Derives t g a c z n)
    (src : formula t a = true) (hidden : hd t h = .hide c i)
    (slot : i < 64) (fit : t.size+n ≤ cap) : Derives t g a h z (n+1) := by
  obtain ⟨ds,rs,v,o,j,sd,sr,read,log,has,rfl⟩ := u
  have size := Nat.le_trans (Nat.le_add_right ..) fit
  have e : h < 65536 := index_word (by rw [formula,hidden]) size
  have lt : i < 65536 := Nat.lt_trans slot (by decide)
  have short : rs.length ≤ cap := Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_add_left ..) fit)
  have hv := head_mono read hidden
  have sm : (introduceRow a h i j).small := by
    simp [introduceRow,Row.small,e,lt,index_word src size,fact_word log has short]
  have hf : formula v h = true := by rw [formula,hv]
  have step : submit v g o (introduceRow a h i j) =
      some {o with facts := o.facts.push ⟨a,h,z⟩} := by
    simp [submit, infer, unary, introduceRow, has, hv, hf, formula_mono read src]
  refine ⟨ds,rs++[introduceRow a h i j],v,{o with facts := o.facts.push ⟨a,h,z⟩},o.facts.size,
    sd,Small.both.mpr ⟨sr,Small.single sm⟩,read,?_,Array.getElem?_push_size,?_⟩
  · rw [checked_prefix,log]
    simp only [Option.bind_some,List.foldlM_cons,step]
    rfl
  rw [List.length_append,List.length_singleton,Nat.add_assoc]

theorem Binders.left (u : Binders t a b h n) (src : formula t a = true)
    (fit : t.size+(n+1) ≤ cap) : Derives t g a h 0 (n+1) := by
  induction u with
  | start =>
    have word := index_word src (Nat.le_trans (Nat.le_add_right ..) fit)
    let ps : List Row := [{op := 33,a := a,b := a},closeRow 0]
    have sm : Small ps := by
      intro r e
      simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl <;> simp [Row.small,closeRow,word]
    have ok : verify (goal t g a a 0) ps = some 0 := by
      simp [verify,ps,goal,readNodes,submit,infer,nullary,src,closeRow,finish]
    obtain ⟨m,d,x⟩ := log_of_verify sm ok
    rw [show m = 1 from Nat.succ.inj x.symm] at d
    exact d
  | next _ e l _ ih =>
    have size := Nat.le_of_succ_le fit
    exact (ih size).introduce src e l size

theorem Binders.right (u : Binders t a b h n) (d : Derives t g a b z k)
    (dst : formula t b = true) (fit : t.size+(k+n) ≤ cap) :
    Derives t g h b z (k+n) := by
  induction u with
  | start => exact d
  | next _ e l free ih =>
    have size := Nat.le_of_succ_le fit
    exact (ih size).hide dst e l free size

theorem nested_bytes (old : Accepted pin cert (goal t g a b s) z k) (u : Binders t a b h n)
    (fit : (goal t g a b s).rows + (k+n+1) ≤ cap) :
    ∃ l r p q, Accepted l p (goal t g a h s) 0 (n+1) ∧ Accepted r q (goal t g h b s) z (k+n) ∧
      l.length = pin.length ∧ r.length = pin.length ∧
      p.length = 4+pin.length+13*(n+2) ∧ q.length = cert.length+13*n := by
  have d := old.proof
  have sc := (request_good old.subject).1
  have src : formula t a = true := sc.domain
  have dst : formula t b = true := sc.observation
  have mid := u.typed src
  have tsize : t.size ≤ (goal t g a b s).rows := Nat.le_succ_of_le (Nat.le_add_right ..)
  have bound : t.size + (k+n) ≤ cap := Nat.le_trans (Nat.add_le_add tsize (Nat.le_succ _)) fit
  have short := Nat.le_trans (Nat.le_add_right ..) bound
  have e : n+1 ≤ k+n := by rw [Nat.add_comm n]; exact Nat.add_le_add_right d.positive _
  have size : (goal t g a h s).rows + (n+1+1) ≤ cap :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ e) _) fit
  have sm : Small [] := fun _ h => False.elim (List.not_mem_nil h)
  obtain ⟨l,hl,len⟩ := repin old.subject sm rfl src mid short
  obtain ⟨r,hr,ren⟩ := repin old.subject sm rfl mid dst short
  obtain ⟨p,hp⟩ := (u.left (g := g) src
    (Nat.le_trans (Nat.add_le_add_left e _) bound)).pack hl size
  obtain ⟨q,hq⟩ := (u.right d dst bound).pack hr fit
  change l.length = pin.length at len
  change r.length = pin.length at ren
  exact ⟨l,r,p,q,hp,hq,len,ren,by rw [hp.bytes,len],
    by rw [hq.bytes,old.bytes,ren,Nat.add_right_comm k n,Nat.mul_add,← Nat.add_assoc (4+_)]⟩

end OathKernel
