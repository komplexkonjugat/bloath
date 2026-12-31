import OathKernel.Tight

/- A shared library producing both facts cannot count one instruction
   twice. Even the two starting facts must be distinct for this family. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000

def atomHead : Head → Bool
  | .atom .. => true
  | _ => false

def direction (t : Table) (r : Row) : Bool :=
  if r.op = 56 then false else if r.op = 57 then true else atomHead (hd t r.b)

def onSide (t : Table) (pol : Bool) (r : Row) :=
  if pol then direction t r else !(direction t r)

def sideCharges (t : Table) (f : Nat → Nat) (rs : List Row) (pol : Bool) :=
  (rs.filter (onSide t pol)).map (charged f pol)

variable {pin : Bytes} {t v : Table} {rs ss ds : List Row} {f : Nat → Nat} {pol : Bool}
    {a b c h n s z i j k l : Nat} {g : Grants} {p q : Fact} {r : Row}
    {x : Facts} {u : Plugs} {o w : Book}

theorem sides_sum (t : Table) (f : Nat → Nat) (rs : List Row) :
    (sideCharges t f rs false).length + (sideCharges t f rs true).length = rs.length := by
  simp only [sideCharges,List.length_map]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    cases e : direction t r <;>
      simp [onSide,e,Nat.succ_add,← Nat.add_assoc] at ih ⊢ <;> exact ih

theorem side_hit (t : Table) (seen : k+2 ∈ rs.map (charged f pol)) :
    k+2 ∈ sideCharges t f rs pol := by
  obtain ⟨r,m,eq⟩ := List.mem_map.mp seen
  refine List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨m,?_⟩,eq⟩
  cases pol <;> simp only [charged,ite_true,Bool.false_eq_true,ite_false] at eq
  · split at eq <;> try contradiction
    rename_i op
    simp [onSide,direction,op]
  split at eq <;> try contradiction
  rename_i op
  simp [onSide,direction,op]

def Origins (t : Table) (f : Nat → Nat) (rs : List Row) (j : Nat) :=
  (atomHead (hd t j) = true → 0 ∈ sideCharges t f rs true) ∧
    ∀ a b c n, hd t a = .conj b c → Binders t a b j n → 0 ∈ sideCharges t f rs false

theorem Origins.intro (p : Origins t f rs i) (h : hd t j = .hide i k) :
    Origins t f rs j := by
  constructor
  · intro e; rw [h] at e; contradiction
  intro a b c n e chain
  cases chain with
  | start => rw [e] at h; contradiction
  | next u eq =>
    rw [eq] at h
    cases h
    exact p.2 a b c _ e u

theorem Origins.initial (f : Nat → Nat) (mem : r ∈ rs) (l : r.op ≠ 56) (e : r.op ≠ 57) :
    Origins t f rs r.b := by
  constructor
  · intro x
    refine List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,?_⟩,by simp [charged,e]⟩
    simp [onSide,direction,l,e,x]
  intro a b c n a' chain
  have zero : atomHead (hd t r.b) = false := by
    cases chain with
    | start => rw [a']; rfl
    | next _ h => rw [h]; rfl
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr
    ⟨mem,by simp [onSide,direction,l,e,zero]⟩,by simp [charged,l]⟩

theorem infer_end (ok : infer t g u x r = some p) : p.b = r.b := by
  unfold infer at ok
  repeat' first | (split at ok) | contradiction | (cases ok; rfl)

theorem origins_fact (mem : r ∈ rs) (prev : ∀ q ∈ x, Origins t f rs q.b)
    (ok : infer t g u x r = some p) : Origins t f rs p.b := by
  rw [infer_end ok]
  by_cases a : r.op = 56
  · simp [infer,a] at ok
    cases e : x[r.c]? <;> rw [e] at ok <;> try contradiction
    rename_i q
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    have h := (of_decide_eq_true (show decide (r.a = q.a ∧ hd t r.b = .hide q.b r.e ∧ r.f = 0)
      = true from by simpa only [unary,a] using good.2)).2.1
    exact (prev q (Array.mem_of_getElem? e)).intro h
  by_cases b : r.op = 57
  · simp [infer,b] at ok
    cases e : x[r.c]? <;> rw [e] at ok <;> try contradiction
    rename_i q
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    have h := good.2
    simp only [unary,b,decide_eq_true_eq] at h
    rw [h.2.1]
    exact prev q (Array.mem_of_getElem? e)
  exact .initial f mem a b

theorem origins_all (subset : ∀ r ∈ ss, r ∈ rs) (prev : ∀ q ∈ o.facts, Origins t f rs q.b)
    (ok : ss.foldlM (submit t g) o = some w) : ∀ q ∈ w.facts, Origins t f rs q.b := by
  induction ss generalizing o with
  | nil => cases ok; exact prev
  | cons r ss ih =>
    rw [List.foldlM_cons] at ok
    cases step : submit t g o r with
    | none => rw [step] at ok; contradiction
    | some next =>
      rw [step] at ok
      apply ih (fun q hq => subset _ (List.mem_cons_of_mem _ hq)) (o := next) _ ok
      unfold submit at step
      split at step
      · split at step <;> try contradiction
        cases step
        exact prev
      split at step <;> try contradiction
      rename_i p hp
      split at step <;> try contradiction
      cases step
      intro q hq
      rcases Array.mem_push.mp hq with old|rfl
      · exact prev _ old
      exact origins_fact (subset r List.mem_cons_self) prev hp

theorem shared_lower (u : ProjectionCase t a b) (chain : Binders t a b h n)
    (req : request pin = some (goal t g a b s)) (both : BothFacts t g a h b 0 0 k) :
    n+1+(n+1) ≤ k := by
  obtain ⟨ds,rs,v,o,i,j,_,_,extra,log,left,right,rfl⟩ := both
  obtain ⟨ps,_,_,_,_,read,_⟩ := pin_parts req
  have combined := append_read read extra
  have first : Numbered #[] (fun _ => 0) := fun _ h => False.elim (Nat.not_lt_zero _ h)
  obtain ⟨f,num⟩ := read_numbered first (empty_model (fun _ _ => False)) combined
  have sc := (request_good req).1
  have w := chain.mono u.target extra
  have p := u.mono extra
  have starts := origins_all (rs := rs) (f := f) (fun _ h => h) (by simp) log
  obtain ⟨c,x,l,ha,hb,_⟩ := p.form
  have z := (starts _ (Array.mem_of_getElem? left)).2 a b c n ha w
  have e := (starts _ (Array.mem_of_getElem? right)).1 (show atomHead (hd v b) = true by rw [hb]; rfl)
  have L := charges_count z (fun k lt => side_hit v
    (necessary_charge combined num sc.size log left (p.left w num lt)))
  have R := charges_count e (fun k lt => side_hit v
    (necessary_charge combined num sc.size log right (p.right w num lt)))
  have l := Nat.add_le_add L R
  rw [sides_sum] at l
  exact Nat.le_trans l (Nat.le_add_left ..)

theorem shared_exact (u : ProjectionCase t a b) (chain : Binders t a b h n)
    (req : request pin = some (goal t g a b s))
    (fit : (goal t g a b s).rows + (n+1+(n+1)) ≤ cap) :
    BothFacts t g a h b 0 0 (n+1+(n+1)) ∧ ∀ k, BothFacts t g a h b 0 0 k → n+1+(n+1) ≤ k := by
  have room : (goal t g a b s).rows + (n+2) ≤ cap :=
    Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) _) fit
  obtain ⟨_,l,r,⟨⟨_,L⟩,_⟩,⟨⟨_,R⟩,_⟩,_⟩ := tight_hiding u chain req room
  have le : t.size + (n+1+(n+1)) ≤ cap := Nat.le_trans
    (Nat.add_le_add_right (Nat.le_succ_of_le (Nat.le_add_right ..)) _) fit
  exact ⟨L.proof.join R.proof L.subject R.subject le,fun _ => shared_lower u chain req⟩

end OathKernel
