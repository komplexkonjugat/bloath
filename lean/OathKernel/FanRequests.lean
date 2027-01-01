import OathKernel.Reachable

/- Only the imported grants are free in the linked log. All use the
   producer's address for truth. The local proof keeps every import. -/
namespace OathKernel.Fan

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

def solved : ImportMap := fun _ => .proved 0 0

theorem discharged (z : Nat) : transferred solved z = 0 := by
  have tr : translates solved z 0 := by
    intro i
    simp [solved,ImportFrom.mask,hit_zero]
  exact (transferred_exact _ _).unique tr (bits_lt ..) (by decide)

structure Context (t : Table) : Prop where
  loaded : ∃ ps, Small ps ∧ readNodes #[] ps = some (t,[])
  top : hd t 0 = .top
  service : formula t 56
  subject : identify t 1
  bound : t.size ≤ 256

variable {t u : Table} {g h : Grants} {b y x i j k l n z w : Nat} {ps rs ds : List Row}
  {o : Book} {c : Grant}

theorem Context.truth (ctx : Context t) : formula t 0 := by rw [formula,ctx.top]

theorem Context.word (ctx : Context t) (f : formula t i) : i < 65536 :=
  index_word f (Nat.le_trans ctx.bound (by decide))

def Ports (t : Table) (g : Grants) :=
  ∃ ps, Small ps ∧ (∀ tail, tail ≠ [] → readNodes t tail = some (t,tail) →
    readNodes t (ps ++ tail) = some (t,ps ++ tail)) ∧
    ∀ tail, authorize t #[] (ps ++ tail) = authorize t g tail

theorem Ports.empty (t : Table) : Ports t #[] :=
  ⟨[],by simp [Small],fun _ _ h => h,fun _ => rfl⟩

theorem Ports.push (p : Ports t g) (ctx : Context t) (f : formula t b) (lim : g.size < 64) :
    Ports t (g.push ⟨b,1⟩) := by
  obtain ⟨ps,sm,read,auth⟩ := p
  let r : Row := {op:=16,a:=b,b:=1}
  refine ⟨ps++[r],Small.both.mpr ⟨sm,Small.single (by simp [Row.small,r,ctx.word f])⟩,?_,?_⟩
  · intro tail _ _
    rw [List.append_assoc]
    exact read _ (by simp) rfl
  intro tail
  rw [List.append_assoc,auth,List.singleton_append,authorize]
  simp [r,f,ctx.subject,lim]

theorem Ports.pin (p : Ports t g) (ctx : Context t) (f : formula t b) :
    ∃ qs, Small qs ∧ load qs = some (goal t g 0 b 1) := by
  obtain ⟨ps,sm,read,auth⟩ := p
  obtain ⟨xs,sx,ext⟩ := ctx.loaded
  let r : Row := {op:=17,a:=0,b:=b,c:=1}
  have ok := read [r] (by simp) rfl
  refine ⟨xs++(ps++[r]),Small.both.mpr ⟨sx,Small.both.mpr
    ⟨sm,Small.single (by simp [Row.small,r,ctx.word f])⟩⟩,?_⟩
  rw [load,append_read ext ok]
  change authorize t #[] (ps++[r]) = _
  rw [auth,authorize]
  simp [r,ctx.truth,ctx.subject,f,goal]

def Frame (t : Table) (g : Grants) (b z n k : Nat) (pin cert : Bytes) :=
  Accepted pin cert (goal t g 0 b 1) z n ∧ payloadCost solved pin cert = k

theorem frame (ctx : Context t) (p : Ports t g) (f : formula t b)
    (sm : Small rs) (log : rs.foldlM (submit t g) {} = some o)
    (hit : o.facts[i]? = some ⟨0,b,z⟩)
    (len : rs.length = n) (cost : bill solved rs = k) (lim : n ≤ 128) :
    ∃ pin cert, Frame t g b z n k pin cert := by
  obtain ⟨ps,sp,loadOk⟩ := p.pin ctx f
  have req : request (statement ps) = some (goal t g 0 b 1) :=
    Option.bind_eq_some_iff.mpr ⟨ps,framing.mpr ⟨sp,rfl⟩,loadOk⟩
  have hi := fact_word log hit (len ▸ Nat.le_trans lim (by decide : 128 ≤ cap))
  let proof := rs ++ [closeRow i]
  have sq : Small proof := Small.both.mpr ⟨sm,Small.single (by simp [closeRow,Row.small,hi])⟩
  have size : (goal t g 0 b 1).rows = ps.length := (request_count loadOk).2
  have length : proof.length = n+1 := by rw [← len]; simp [proof]
  have fit : ps.length + proof.length ≤ cap := by
    rw [← size,length]
    have gl : g.size ≤ 64 := (load_total loadOk).1.size
    exact Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add ctx.bound gl))
      (Nat.succ_le_succ lim)) (by decide)
  have opened : openProof (statement ps) (certificate ps proof) = some proof :=
    proof_frame.mpr ⟨Nat.le_trans (Nat.le_add_right ..) fit,sq,rfl⟩
  refine ⟨_,_,⟨req,?_,exact_check.mpr ⟨ps,proof,_,sp,sq,rfl,rfl,?_,fit,loadOk,?_⟩⟩,?_⟩
  · rw [certificate_length,size,length]
  · rw [size,length]; exact Nat.le_refl _
  · exact log_verify (t := t) (ds := []) rfl log hit 1
  rw [payloadCost,opened,Option.getD_some]
  unfold proof
  rw [bill_append,cost]
  rfl

def get (b i : Nat) : Row := {op:=32,a:=0,b:=b,e:=i}
def takeFact (o : Book) (b z : Nat) : Book := {o with facts := o.facts.push ⟨0,b,z⟩}

theorem get_ok (ctx : Context t) (f : formula t b) (port : g[i]? = some ⟨b,1⟩) (o : Book) :
    submit t g o (get b i) = some (takeFact o b (single i)) := by
  simp [submit,get,infer,port,ctx.top,ctx.truth,f,takeFact]

def pairRow (b i j : Nat) : Row := {op:=65,a:=0,b:=b,c:=i,d:=j}

theorem pair_ok (ctx : Context t) (head : hd t b = .conj x y)
    (l : o.facts[i]? = some ⟨0,x,z⟩) (r : o.facts[j]? = some ⟨0,y,w⟩) :
    submit t g o (pairRow b i j) = some (takeFact o b (union z w)) := by
  have f : formula t b := by rw [formula,head]
  simp [submit,pairRow,infer,l,r,binary,ctx.truth,f,head,takeFact]

def clientGrant : Grants := #[⟨56,1⟩]
def introRow (b : Nat) : Row := {op:=40,a:=56,b:=b}

theorem client (ctx : Context t) (head : hd t b = .disj 56 x) :
    ∃ pin cert, Frame t clientGrant b (single 0) 3 2 pin cert := by
  have f : formula t b := by rw [formula,head]
  let o := takeFact {} 56 (single 0)
  let l := {o with facts := o.facts.push ⟨56,b,0⟩}
  have a : submit t clientGrant {} (get 56 0) = some o := get_ok ctx ctx.service rfl _
  have c : submit t clientGrant o (introRow b) = some l := by
    simp [submit,introRow,infer,nullary,head,ctx.service,f,l]
  have d : submit t clientGrant l (cutRow 0 b 0 1) = some (takeFact l b (single 0)) := by
    have e := cut_one (book := l) (g := clientGrant) (i := 0) (j := 1) (c := 56)
      (z := single 0) (y := 0) ctx.truth f rfl rfl
    rw [show union (single 0) 0 = single 0 by rfl] at e
    exact e
  refine frame (rs := [get 56 0,introRow b,cutRow 0 b 0 1]) (i := 2) (g := clientGrant)
    (o := takeFact l b (single 0)) ctx ((Ports.empty _).push ctx ctx.service (by decide)) f
    ?_ ?_ rfl rfl rfl (by decide)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [get,introRow,cutRow,Row.small,ctx.word f]
  simp [a,c,d]

end OathKernel.Fan
