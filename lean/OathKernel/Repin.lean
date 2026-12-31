import OathKernel.Composition

/- A consumer can make a new pair of pins without inspecting the private
   proof tables. Existing grants and the subject are unchanged. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

variable {pin cert : Bytes} {t v : Table} {g gs : Grants}
    {a b c h z n s i j : Nat} {ps rs ds : List Row}

theorem identify_mono (read : readNodes t ds = some (v, [])) (p : identify t i = true) :
    identify v i = true := by
  have lt := value_lt (Bool.and_eq_true_iff.mp p).1
  rw [identify,value,hd,fv,keep_cell read lt]
  exact p

theorem replace_goal {x y : Nat} (small : Small rs)
    (ok : authorize t gs rs = some (goal t g a b s))
    (read : readNodes t ds = some (v, []))
    (l : formula v x = true) (r : formula v y = true) (fit : v.size ≤ cap) :
    ∃ qs, Small qs ∧ readNodes v qs = some (v,qs) ∧ authorize v gs qs = some (goal v g x y s) := by
  induction rs generalizing gs with
  | nil => contradiction
  | cons p rs ih =>
    have word := small _ List.mem_cons_self
    rw [authorize] at ok
    split at ok <;> try contradiction
    rename_i head
    split at ok
    next grant =>
      obtain ⟨qs,sq,_,q⟩ := ih (fun _ h => small _ (List.mem_cons_of_mem _ h)) ok
      refine ⟨p::qs,?_,?_,?_⟩
      · intro w e
        rcases List.mem_cons.mp e with rfl|e
        · exact word
        exact sq _ e
      · simp [readNodes,grant.1]
      rw [authorize,ite_eq_left ⟨head.1,head.2.1,head.2.2.1,formula_mono read head.2.2.2⟩,
        ite_eq_left ⟨grant.1,grant.2.1,identify_mono read grant.2.2.1,grant.2.2.2⟩]
      exact q
    split at ok <;> try contradiction
    rename_i stop
    unfold goal at ok
    cases ok
    let q : Row := {op := 17,a := x,b := y,c := p.c}
    refine ⟨[q],Small.single ?_,rfl,?_⟩
    · simp [Row.small,q,index_word l fit,index_word r fit,word.2.2.2.1]
    simp [q,authorize,l,r,identify_mono read stop.2.2.1,goal]

theorem pin_parts (h : request pin = some (goal t g a b s)) :
    ∃ ds rs, pin = statement (ds++rs) ∧ Small ds ∧ Small rs ∧
      readNodes #[] ds = some (t,[]) ∧ authorize t #[] rs = some (goal t g a b s) := by
  obtain ⟨ps,sm,eq,loadOk,_⟩ := request_rows h
  unfold load at loadOk
  split at loadOk <;> try contradiction
  rename_i v rs read
  have e : t = v := (authorize_scoped (g := #[]) (by decide) (by simp) loadOk).2
  subst v
  obtain ⟨ds,rfl,re⟩ := split_read read
  exact ⟨ds,rs,eq,(Small.both.mp sm).1,(Small.both.mp sm).2,re,loadOk⟩

theorem repin {x y : Nat} (h : request pin = some (goal t g a b s))
    (small : Small ds) (read : readNodes t ds = some (v,[]))
    (l : formula v x = true) (r : formula v y = true) (fit : v.size ≤ cap) :
    ∃ target, request target = some (goal v g x y s) ∧ target.length = pin.length+13*ds.length := by
  obtain ⟨ps,rs,_,sp,sr,re,auth⟩ := pin_parts h
  obtain ⟨qs,sq,more,ok⟩ := replace_goal sr auth read l r fit
  have size : (goal v g x y s).rows = (goal t g a b s).rows + ds.length := by
    simp only [goal,Request.rows,read_size read]
    rw [Nat.add_right_comm t.size,Nat.add_right_comm _ ds.length]
  let out := (ps++ds)++qs
  have sm : Small out := Small.both.mpr ⟨Small.both.mpr ⟨sp,small⟩,sq⟩
  have req : request (statement out) = some (goal v g x y s) := by
    refine Option.bind_eq_some_iff.mpr ⟨out,framing.mpr ⟨sm,rfl⟩,?_⟩
    rw [load,append_read (append_read re read) more]
    exact ok
  exact ⟨_,req,by rw [request_bytes req,request_bytes h,size,Nat.mul_add,Nat.add_assoc]⟩

theorem repin_bytes {target : Bytes}
    (old : Accepted pin cert (goal t g a b s) z n)
    (req : request target = some (goal v g a b s))
    (extra : readNodes t ds = some (v,[]))
    (fit : (goal v g a b s).rows + (n+1) ≤ cap) :
    ∃ proof, Accepted target proof (goal v g a b s) z n ∧
      proof.length + pin.length = cert.length + target.length := by
  have bound : v.size + n ≤ cap := Nat.le_trans (Nat.add_le_add
    (Nat.le_succ_of_le (Nat.le_add_right ..)) (Nat.le_succ _)) fit
  obtain ⟨proof,h⟩ := (old.proof.weaken old.subject extra bound).pack req fit
  refine ⟨proof,h,?_⟩
  rw [h.bytes,old.bytes,Nat.add_right_comm _ (13*_),
    Nat.add_right_comm (4+pin.length) (13*_),Nat.add_right_comm 4]

theorem hide_left (src : formula t a = true) (hidden : hd t h = .hide a i)
    (slot : i < 64) (fit : t.size ≤ cap) : Derives t g a h 0 2 := by
  have e : h < 65536 := index_word (by rw [formula,hidden]) fit
  have lt : i < 65536 := Nat.lt_trans slot (by decide)
  have small : Small (leftRows a h i) := by
    intro r hr
    simp only [leftRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [Row.small,index_word src fit,e,lt]
  obtain ⟨n,d,p⟩ := log_of_verify small (left_project (g := g) src hidden 0)
  change 2+1 = n+1 at p
  rw [Nat.succ.inj p]
  exact d

theorem Derives.hide (d : Derives t g a b z n)
    (dst : formula t b = true) (hidden : hd t h = .hide a i)
    (slot : i < 64) (free : absent t b i) (fit : t.size + n ≤ cap) :
    Derives t g h b z (n+1) := by
  obtain ⟨ds,rs,v,o,j,sd,sr,read,log,has,rfl⟩ := d
  have size := Nat.le_trans (Nat.le_add_right ..) fit
  have e : h < 65536 := index_word (by rw [formula,hidden]) size
  have lt : i < 65536 := Nat.lt_trans slot (by decide)
  have short : rs.length ≤ cap := Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_add_left ..) fit)
  have hv : hd v h = .hide a i := by
    rw [hd,keep_cell read (head_lt hidden (by intro; contradiction))]; exact hidden
  have fv : absent v b i := by
    rw [absent,fr,keep_cell read (formula_lt dst)]; exact free
  have sm : (openRow h b i j).small := by
    simp [openRow,Row.small,e,lt,index_word dst size,fact_word log has short]
  refine ⟨ds,rs++[openRow h b i j],v,{o with facts := o.facts.push ⟨h,b,z⟩},o.facts.size,
    sd,Small.both.mpr ⟨sr,Small.single sm⟩,read,?_,Array.getElem?_push_size,?_⟩
  · rw [checked_prefix,log]
    simp only [Option.bind_some,List.foldlM_cons,right_project hv fv (formula_mono read dst) has]
    rfl
  rw [List.length_append,List.length_singleton,Nat.add_assoc]

end OathKernel
