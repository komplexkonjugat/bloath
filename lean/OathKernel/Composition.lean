import OathKernel.Frames

/- The same table of grants is required, including its order and identities.
   The proof suffixes allocate their private slots independently. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

variable {pin target cert : Bytes} {t v w : Table} {g : Grants}
    {a b c z y n k s i j : Nat} {rs ss ds : List Row} {book : Book}

theorem index_word (p : formula t i = true) (le : t.size ≤ cap) : i < 65536 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (formula_lt p)) le)

theorem fact_word {p : Fact} (log : rs.foldlM (submit t g) {} = some book)
    (has : book.facts[i]? = some p) (le : rs.length ≤ cap) : i < 65536 := by
  obtain ⟨index,_⟩ := Array.getElem?_eq_some_iff.mp has
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt index) (Nat.le_trans (fold_facts log) le))

theorem node_mono (read : readNodes t ds = some (v, [])) : t.size ≤ v.size := by
  rw [read_size read]; exact Nat.le_add_right ..

theorem formula_mono (read : readNodes t ds = some (v, [])) (p : formula t i = true) :
    formula v i = true := by
  rw [formula, hd, keep_cell read (formula_lt p)]
  exact p

theorem Derives.weaken (h : Derives t g a b z n)
    (req : request pin = some (goal t g a b s))
    (extra : readNodes t ds = some (v, [])) (fit : v.size + n ≤ cap) :
    Derives v g a b z n := by
  obtain ⟨ps,rs,w,book,j,sp,sr,read,log,has,rfl⟩ := h
  obtain ⟨sc,all⟩ := request_good req
  obtain ⟨d,model⟩ := all (fun _ _ => False)
  let addr := IndexMap.shift t.size ds.length
  let m := Maps.offset addr {}
  have ren : Renames m.node t v := unchanged model (node_mono extra)
    (fun _ p => keep_cell extra p) (fun _ p => IndexMap.before p)
  have le : v.size + (ps.length+rs.length) ≤ 65536 := Nat.le_succ_of_le fit
  obtain ⟨qs,u,l,re,new⟩ := move_nodes (m := m) ren (Nat.le_refl t.size)
    (j := ds.length) rfl (read_size extra).symm
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) le) read
  obtain ⟨_,mw,_⟩ := read_extends model read
  have fixed : FixedGrants m.node g := fun x hx =>
    IndexMap.before (formula_lt (sc.valid x hx).1)
  have room : Book.size {} + rs.length ≤ 65536 := by
    rw [show Book.size {} = 0 from rfl,Nat.zero_add]
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_left ..) le)
  obtain ⟨ss,o,a',log',car⟩ := move_block new mw.ordered fixed (offset_aligned addr {})
    (Carried.empty ..) room log
  refine ⟨qs,ss,u,o,m.fact.atIndex j,l.short sp,a'.short sr,re,log',?_,?_⟩
  · have eq := Saved.get car.facts has
    have fa : m.node.atIndex a = a := IndexMap.before (formula_lt sc.domain)
    have fb : m.node.atIndex b = b := IndexMap.before (formula_lt sc.observation)
    simp only [Fact.rename,fa,fb] at eq
    exact eq
  rw [l.length,a'.length]

theorem Derives.contract (h : Derives v g a b z n)
    (small : Small ds) (read : readNodes t ds = some (v, [])) :
    Derives t g a b z (ds.length+n) := by
  obtain ⟨qs,rs,w,o,j,sq,sr,re,log,has,rfl⟩ := h
  exact ⟨ds++qs,rs,w,o,j,Small.both.mpr ⟨small,sq⟩,sr,append_read read re,log,has,
    by rw [List.length_append,Nat.add_assoc]⟩

def cutRow (a b i j : Nat) : Row := {op := 64,a := a,b := b,c := i,d := j}

theorem cut_one (src : formula t a = true) (dst : formula t b = true)
    (l : book.facts[i]? = some ⟨a,c,z⟩) (r : book.facts[j]? = some ⟨c,b,y⟩) :
    submit t g book (cutRow a b i j) =
      some {book with facts := book.facts.push ⟨a,b,union z y⟩} := by
  simp [submit,cutRow,infer,l,r,binary,src,dst]

def BothFacts (t : Table) (g : Grants) (a c b z y n : Nat) :=
  ∃ ds rs v o, ∃ i j : Nat, Small ds ∧ Small rs ∧ readNodes t ds = some (v,[]) ∧
    rs.foldlM (submit v g) {} = some o ∧ o.facts[i]? = some ⟨a,c,z⟩ ∧
    o.facts[j]? = some ⟨c,b,y⟩ ∧ ds.length+rs.length = n

theorem join_logs {ω : Relations} {d : Den} {o : Book} (model : Model ω t d)
    (sl : Small rs) (sr : Small ss)
    (left : rs.foldlM (submit t g) {} = some book) (l : book.facts[i]? = some ⟨a,c,z⟩)
    (right : ss.foldlM (submit t g) {} = some o) (r : o.facts[j]? = some ⟨c,b,y⟩)
    (fit : rs.length + ss.length ≤ cap) :
    ∃ qs b', ∃ u : Nat, Small qs ∧ qs.foldlM (submit t g) {} = some b' ∧
      b'.facts[i]? = some ⟨a,c,z⟩ ∧ b'.facts[u]? = some ⟨c,b,y⟩ ∧
      qs.length = rs.length+ss.length := by
  let m := Maps.offset .same book
  have ren : Renames m.node t t := unchanged model (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  have le : book.size + ss.length ≤ 65536 := by
    rw [book_count left,show Book.size {} = 0 from rfl,Nat.zero_add]
    exact Nat.le_succ_of_le fit
  obtain ⟨ps,u,reloc,log,car⟩ := move_block ren model.ordered (fun _ _ => rfl)
    (offset_aligned .same book) (Carried.empty ..) le right
  have old := retains_fact log l
  have new : u.facts[m.fact.atIndex j]? = some ⟨c,b,y⟩ := Saved.get car.facts r
  have both : (rs ++ ps).foldlM (submit t g) {} = some u := by
    rw [checked_prefix,left]; exact log
  exact ⟨rs++ps,u,_,Small.both.mpr ⟨sl,reloc.short sr⟩,both,old,new,
    by rw [List.length_append,reloc.length]⟩

theorem BothFacts.cut (p : BothFacts t g a c b z y n)
    (src : formula t a = true) (dst : formula t b = true)
    (fit : t.size + n ≤ cap) : Derives t g a b (union z y) (n+1) := by
  obtain ⟨ds,rs,v,o,i,j,sd,sr,read,both,old,new,rfl⟩ := p
  have size : rs.length ≤ cap := Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_add_left ..) fit)
  have bound := Nat.le_trans (Nat.le_add_right ..) fit
  let row := cutRow a b i j
  have sm : row.small := by
    simp [row,cutRow,Row.small,index_word src bound,index_word dst bound,
      fact_word both old size,fact_word both new size]
  refine ⟨ds,rs++[row],v,{o with facts := o.facts.push ⟨a,b,union z y⟩},o.facts.size,sd,
    Small.both.mpr ⟨sr,Small.single sm⟩,read,?_,Array.getElem?_push_size,?_⟩
  · rw [checked_prefix,both]
    simp only [Option.bind_some,List.foldlM_cons,row,
      cut_one (formula_mono read src) (formula_mono read dst) old new]
    rfl
  rw [List.length_append,List.length_singleton,Nat.add_assoc]

theorem Derives.join (x : Derives t g a c z n) (y' : Derives t g c b y k)
    (left : request pin = some (goal t g a c s)) (right : request target = some (goal t g c b s))
    (fit : t.size + (n+k) ≤ cap) : BothFacts t g a c b z y (n+k) := by
  obtain ⟨ds,rs,v,o,i,sd,sr,rd,log,l,rfl⟩ := x
  have room : v.size + k ≤ cap := by
    rw [read_size rd,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.le_add_right ..) _) _) fit
  obtain ⟨ps,ss,u,q,j,sp,st,re,replay,r,rfl⟩ := y'.weaken right rd room
  have le : u.size + (rs.length+ss.length) ≤ cap := by
    rw [read_size re,read_size rd,Nat.add_assoc t.size,Nat.add_assoc t.size,
      Nat.add_add_add_comm ds.length ps.length]
    exact fit
  have count : rs.length + ss.length ≤ cap := Nat.le_trans (Nat.le_add_left ..) le
  obtain ⟨_,all⟩ := request_good left
  obtain ⟨d,model⟩ := all (fun _ _ => False)
  obtain ⟨_,mv,_⟩ := read_extends model rd
  obtain ⟨_,mu,_⟩ := read_extends mv re
  obtain ⟨o',copy,old⟩ := extend_block mv (node_mono re) (fun _ p => keep_cell re p)
    (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right ..) count)) log
  have read := append_read rd re
  obtain ⟨qs,m,f,sm,go,L,R,len⟩ := join_logs mu sr st copy (old l) replay r count
  refine ⟨ds++ps,qs,u,m,i,f,Small.both.mpr ⟨sd,sp⟩,sm,read,go,L,R,?_⟩
  rw [List.length_append,len,Nat.add_add_add_comm ds.length ps.length]

theorem Derives.cut (x : Derives t g a c z n) (y' : Derives t g c b y k)
    (left : request pin = some (goal t g a c s)) (right : request target = some (goal t g c b s))
    (fit : t.size + (n+k) ≤ cap) : Derives t g a b (union z y) (n+k+1) :=
  (x.join y' left right fit).cut (request_good left).1.domain (request_good right).1.observation fit

theorem cut_bytes {l r p q : Bytes}
    (left : Accepted l p (goal t g a c s) z n)
    (right : Accepted r q (goal t g c b s) y k)
    (req : request pin = some (goal t g a b s))
    (fit : (goal t g a b s).rows + (n+k+1+1) ≤ cap) :
    ∃ cert, Accepted pin cert (goal t g a b s) (union z y) (n+k+1) ∧
      cert.length + (4 + pin.length) = p.length + q.length := by
  have le : t.size + (n+k) ≤ cap := Nat.le_trans (Nat.add_le_add
    (Nat.le_succ_of_le (Nat.le_add_right ..)) (Nat.le_succ_of_le (Nat.le_succ _))) fit
  obtain ⟨out,h⟩ := (left.proof.cut right.proof left.subject right.subject le).pack req fit
  refine ⟨out,h,?_⟩
  rw [h.bytes,left.bytes,right.bytes,request_bytes left.subject,request_bytes right.subject,
    request_bytes req,Nat.add_right_comm n k 1,Nat.add_assoc (n+1),Nat.mul_add]
  change _ = (4 + (2+13*(goal t g a b s).rows) + _) + (4 + (2+13*(goal t g a b s).rows) + _)
  rw [← Nat.add_assoc _ (13*(n+1)) (13*(k+1)),Nat.add_right_comm _ (13*(k+1)),
    Nat.add_assoc _ (4+_) (13*(k+1))]

end OathKernel
