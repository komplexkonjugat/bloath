import OathKernel.Relocate

/- A derivation counts private expressions and instructions, excluding the
   final answer. A byte frame also pays for one answer and the entire pin. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

def Derives (t : Table) (g : Grants) (a b z n : Nat) :=
  ∃ ds rs v book, ∃ j : Nat, Small ds ∧ Small rs ∧ readNodes t ds = some (v, []) ∧
    rs.foldlM (submit v g) {} = some book ∧
    book.facts[j]? = some ⟨a,b,z⟩ ∧ ds.length + rs.length = n

def Request.rows (s : Request) := s.nodes.size + s.grants.size + 1

structure Accepted (pin cert : Bytes) (s : Request) (z n : Nat) : Prop where
  subject : request pin = some s
  size : cert.length = 6 + 13 * (s.rows + (n+1))
  pass : run (s.rows + (n+1)) pin cert = some z

variable {pin cert : Bytes} {t v : Table} {rs ss ds : List Row} {r : Row}
  {k a b z n s i j : Nat} {g : Grants} {book last : Book} {p : Request}

theorem Small.both : Small (rs ++ ss) ↔ Small rs ∧ Small ss := by
  constructor
  · intro h
    exact ⟨fun _ e => h _ (List.mem_append.mpr (.inl e)),
      fun _ e => h _ (List.mem_append.mpr (.inr e))⟩
  rintro ⟨l,u⟩ r e
  exact (List.mem_append.mp e).elim (l r) (u r)

theorem Small.single (h : r.small) : Small [r] := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact h

theorem submit_op (ok : submit t g book r = some last) : 20 ≤ r.op := by
  unfold submit at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i plug e
    unfold plugStep at e
    split at e
    next tag => rw [tag]; exact Nat.le_refl _
    split at e <;> try contradiction
    rename_i tag
    rw [tag.1]; exact Nat.le_succ _
  rename_i h
  exact Nat.le_trans (by decide : 20 ≤ 32) (Nat.le_of_not_gt h)

theorem block_ops (ok : rs.foldlM (submit t g) book = some last) : actions rs := by
  induction rs generalizing book with
  | nil => intro _ h; contradiction
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    cases e : submit t g book r with
    | none => rw [e] at ok; contradiction
    | some next =>
      rw [e] at ok
      intro q h
      rcases List.mem_cons.mp h with rfl|l
      · exact submit_op e
      exact ih (book := next) ok _ l

theorem log_verify (read : readNodes t ds = some (v, []))
    (log : rs.foldlM (submit v g) {} = some book)
    (has : book.facts[j]? = some ⟨a,b,z⟩) (s : Nat) :
    verify (goal t g a b s) (ds ++ (rs ++ [closeRow j])) = some z := by
  have ops : actions (rs ++ [closeRow j]) := by
    intro r h
    rcases List.mem_append.mp h with e|e
    · exact block_ops log _ e
    rw [List.mem_singleton.mp e]
    exact of_decide_eq_true rfl
  rw [← forward_eq,forward,goal]
  simp only [append_defs read ops,feed_append,log]
  simp [finish,closeRow,has]

theorem log_of_verify (short : Small rs) (ok : verify (goal t g a b s) rs = some z) :
    ∃ n, Derives t g a b z n ∧ rs.length = n+1 := by
  unfold verify at ok
  split at ok <;> try contradiction
  rename_i v tail read
  split at ok <;> try contradiction
  rename_i r rev sep
  split at ok <;> try contradiction
  rename_i book log
  unfold finish at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i p lookup
  split at ok <;> try contradiction
  rename_i good
  cases ok
  have e := congrArg List.reverse sep
  rw [List.reverse_reverse,List.reverse_cons] at e
  obtain ⟨ds,h,read'⟩ := split_read read
  rw [h,e] at short ⊢
  have small := Small.both.mp short
  refine ⟨ds.length+rev.reverse.length,⟨ds,rev.reverse,v,book,r.a,small.1,
    (Small.both.mp small.2).1,read',log,?_,rfl⟩,?_⟩
  · rw [lookup]
    exact congrArg some (show p = ⟨a,b,p.used⟩ from by
      rw [← (show p.a = a from good.1),← (show p.b = b from good.2)])
  rw [List.length_append,List.length_append,List.length_singleton,Nat.add_assoc]

theorem request_rows (h : request pin = some p) :
    ∃ rs, Small rs ∧ pin = statement rs ∧ load rs = some p ∧ rs.length = p.rows := by
  obtain ⟨rs,e,l⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨short,eq⟩ := framing.mp e
  exact ⟨rs,short,eq,l,(request_count l).2.symm⟩

theorem request_good (h : request pin = some p) :
    Scoped p ∧ ∀ ω, ∃ d, Model ω p.nodes d := by
  obtain ⟨_,_,_,ok,_⟩ := request_rows h
  exact load_total ok

theorem request_bytes (h : request pin = some p) : pin.length = 2 + 13 * p.rows := by
  obtain ⟨rs,_,rfl,_,e⟩ := request_rows h
  rw [statement_length,e]

theorem Accepted.cost (h : Accepted pin cert p z n) (k : Nat) :
    run k pin cert = some z ↔ p.rows + (n+1) ≤ min k cap := by
  rw [threshold h.pass k,h.size,Nat.add_le_add_iff_left]
  have lim : p.rows + (n+1) ≤ cap := by
    obtain ⟨_,_,_,m,_,_,_,_,_,l,size⟩ := run_storage h.pass
    rw [h.size] at size
    rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) (Nat.add_left_cancel size)]
    exact l
  exact ⟨fun x => Nat.le_min.mpr ⟨Nat.le_of_mul_le_mul_left x (by decide),lim⟩,
    fun x => Nat.mul_le_mul_left _ (Nat.le_trans x (Nat.min_le_left ..))⟩

theorem Accepted.bytes (h : Accepted pin cert p z n) :
    cert.length = 4 + pin.length + 13 * (n+1) := by
  rw [h.size,request_bytes h.subject,Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc]

theorem accepted_of_run (h : run k pin cert = some z) :
    ∃ p n, Accepted pin cert p z n := by
  obtain ⟨ps,qs,p,sm,sq,rfl,rfl,_,fit,good,ok⟩ := exact_check.mp h
  have req : request (statement ps) = some p :=
    Option.bind_eq_some_iff.mpr ⟨ps, framing.mpr ⟨sm,rfl⟩,good⟩
  obtain ⟨n,_,len⟩ := log_of_verify (t := p.nodes) (g := p.grants)
    (a := p.domain) (b := p.observation) (s := p.subject) sq ok
  have size : p.rows = ps.length := (request_count good).2
  refine ⟨p,n,req,?_,?_⟩
  · rw [certificate_length,size,len]
  rw [size,← len]
  exact exact_check.mpr ⟨_,_,_,sm,sq,rfl,rfl,Nat.le_refl _,fit,good,ok⟩

theorem Accepted.proof (h : Accepted pin cert (goal t g a b s) z n) :
    Derives t g a b z n := by
  obtain ⟨p,qs,e,f,_,_,_⟩ := sound h.pass
  rw [h.subject] at e
  cases e
  obtain ⟨ps,_,eq,_,len⟩ := request_rows h.subject
  rw [eq] at f
  obtain ⟨_,sq,ec⟩ := proof_frame.mp f
  have sz := h.size
  rw [ec,certificate_length,len] at sz
  have l := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) (Nat.add_left_cancel sz))
  have runOk := h.pass
  unfold run at runOk
  rw [eq] at runOk
  have req := h.subject
  rw [eq] at req
  split at runOk <;> try contradiction
  rw [req,f] at runOk
  obtain ⟨m,p,e⟩ := log_of_verify sq runOk
  rw [e] at l
  rw [← Nat.succ.inj l]
  exact p

theorem Derives.pack (h : Derives t g a b z n)
    (req : request pin = some (goal t g a b s))
    (fit : (goal t g a b s).rows + (n+1) ≤ cap) :
    ∃ cert, Accepted pin cert (goal t g a b s) z n := by
  obtain ⟨ds,rs,v,book,j,sd,sr,read,log,has,rfl⟩ := h
  have bound : rs.length ≤ cap := Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left ..) fit))
  obtain ⟨index,_⟩ := Array.getElem?_eq_some_iff.mp has
  have sj : j < 65536 := Nat.lt_of_le_of_lt (Nat.le_of_lt index)
    (Nat.lt_succ_of_le (Nat.le_trans (fold_facts log) bound))
  let qs := ds ++ (rs ++ [closeRow j])
  have short : Small qs := Small.both.mpr ⟨sd,Small.both.mpr
    ⟨sr,Small.single (by simp [Row.small,closeRow,sj])⟩⟩
  have len : qs.length = ds.length+rs.length+1 := by simp [qs,Nat.add_assoc]
  obtain ⟨ps,sm,eq,loadOk,l⟩ := request_rows req
  refine ⟨certificate ps qs,req,?_,exact_check.mpr ⟨ps,qs,_,sm,short,eq,rfl,?_,?_,loadOk,
    log_verify read log has s⟩⟩
  · rw [certificate_length,l,len]
  · rw [l,len]; exact Nat.le_refl _
  rw [l,len]; exact fit

end OathKernel
