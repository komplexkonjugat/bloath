import OathKernel.FanClients

namespace OathKernel.Fan

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

variable {t u v : Table} {g : Grants} {b x i n : Nat} {ps rs ds : List Row} {p : Head}

theorem keep (read : readNodes t ds = some (v,[])) (e : hd t i = p)
    (good : p ≠ .bad := by intro; contradiction) : hd v i = p := by
  rw [hd,keep_cell read (head_lt e good)]
  exact e

theorem TreeOf.extend (a : TreeOf t g b n) (read : readNodes t ds = some (v,[])) :
    TreeOf v g b n := by
  induction a with
  | first e h => exact .first (keep read e) (keep read h)
  | more _ e h u ih => exact .more ih (keep read e) (keep read h) (keep read u)

theorem Context.extend (ctx : Context t) (read : readNodes t ds = some (v,[]))
    (sm : Small ds) (le : v.size ≤ 256) : Context v := by
  obtain ⟨xs,sx,a⟩ := ctx.loaded
  exact ⟨⟨xs++ds,Small.both.mpr ⟨sx,sm⟩,append_read a read⟩,keep read ctx.top,
    formula_mono read ctx.service,identify_mono read ctx.subject,le⟩

theorem one {r : Row} (op : r.op < 16) (arityOk : arity t r.expr) :
    readNodes t [r] = some (add t r.expr,[]) := by
  rw [readNodes,ite_eq_left (.inl op),ite_eq_left arityOk]; rfl

theorem branch (ctx : Context t) (l : i < 65536) :
    ∃ ds v a e, Small ds ∧ readNodes t ds = some (v,[]) ∧ ds.length = 2 ∧
      hd v a = .atom 1 i ∧ hd v e = .disj 56 a := by
  let r : Row := {op:=15,a:=1,b:=i}
  let s : Row := {op:=11,a:=56,b:=t.size}
  let u := add t (.atom 1 i)
  let v := add u (.disj 56 t.size)
  have f : readNodes t [r] = some (u,[]) :=
    one (of_decide_eq_true rfl) (Bool.and_eq_true_iff.mp ctx.subject).1
  have x : hd u t.size = .atom 1 i := by unfold u; rw [hd,new_peek]
  have g : readNodes u [s] = some (v,[]) := one (of_decide_eq_true rfl)
    (Bool.and_eq_true_iff.mpr ⟨formula_mono f ctx.service,by rw [formula,x]⟩)
  have j := Nat.lt_of_le_of_lt ctx.bound (by decide : 256 < 65536)
  exact ⟨_,v,t.size,u.size,Small.both.mpr
    ⟨Small.single (by simp [Row.small,r,l]),Small.single (by simp [Row.small,s,j])⟩,
    append_read f g,rfl,keep g x,by unfold v; rw [hd,new_peek]⟩

theorem join (ctx : Context t) (a : formula t b) (e : formula t x) :
    ∃ ds v j, Small ds ∧ readNodes t ds = some (v,[]) ∧ ds.length = 1 ∧ hd v j = .conj b x := by
  let r : Row := {op:=10,a:=b,b:=x}
  refine ⟨[r],add t (.conj b x),t.size,Small.single (by simp [Row.small,r,ctx.word a,ctx.word e]),
    one (of_decide_eq_true rfl) (Bool.and_eq_true_iff.mpr ⟨a,e⟩),rfl,?_⟩
  rw [hd,new_peek]

def extra (n : Nat) := 2+n*3

theorem extra_le (a : n < 64) : 57+extra n ≤ 256 := by
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ a)) _) _) (by decide)

theorem heads (ctx : Context t) (sz : t.size = 57) (l : n < 64) :
    ∃ ds v g b, Small ds ∧ readNodes t ds = some (v,[]) ∧ ds.length = extra n ∧
      Context v ∧ TreeOf v g b n := by
  induction n with
  | zero =>
    obtain ⟨ds,v,_,_,sm,r,len,a,e⟩ := branch ctx (by decide : 1 < 65536)
    have bound : v.size ≤ 256 := by rw [read_size r,sz,len]; decide
    exact ⟨ds,v,_,_,sm,r,len,ctx.extend r sm bound,.first a e⟩
  | succ n ih =>
    obtain ⟨ds,v,g,b,sm,r,len,new,tree⟩ := ih (Nat.lt_of_succ_lt l)
    obtain ⟨us,u,a,e,su,ru,lu,atom,orHead⟩ :=
      branch new (Nat.lt_trans (Nat.succ_lt_succ l) (by decide : 65 < 65536))
    have three : extra (n+1) = extra n+3 := by rw [extra,extra,Nat.succ_mul,Nat.add_assoc]
    have bound : u.size+1 ≤ 256 := by
      rw [read_size ru,read_size r,lu,len,sz,Nat.add_assoc,Nat.add_assoc,← three]
      exact extra_le l
    have next := new.extend ru su (Nat.le_of_succ_le bound)
    obtain ⟨ws,w,j,sw,rw',lw,last⟩ :=
      join next (formula_mono ru tree.typed) (show formula u e by rw [formula,orHead])
    have fit : w.size ≤ 256 := by rw [read_size rw',lw]; exact bound
    refine ⟨ds++us++ws,w,_,j,Small.both.mpr ⟨Small.both.mpr ⟨sm,su⟩,sw⟩,
      append_read (append_read r ru) rw',?_,next.extend rw' sw fit,
      .more (tree.extend (append_read ru rw')) (keep rw' atom) (keep rw' orHead) last⟩
    rw [List.length_append,List.length_append,lu,lw,len,three]

end OathKernel.Fan
