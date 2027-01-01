import OathKernel.Repin

/- The hidden head may be absent from the original pin. Its insertion
   shifts every private expression address, even for an old library. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

variable {pin cert : Bytes} {t v : Table} {g : Grants}
    {a b c h z n k s i j : Nat} {ps rs ds : List Row}

theorem Derives.positive (d : Derives t g a b z n) : 1 ≤ n := by
  obtain ⟨ds,rs,v,o,j,_,_,_,log,has,rfl⟩ := d
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp has
  exact Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
    (Nat.le_trans (fold_facts log) (Nat.le_add_left ..))

def hideRows (a i : Nat) : List Row := [{op := 19,a := a,b := i}]

theorem hide_append (src : formula t a = true) (slot : i < 64) (fit : t.size ≤ cap) :
    Small (hideRows a i) ∧ readNodes t (hideRows a i) = some (add t (.hide a i),[]) := by
  have lt : i < 65536 := Nat.lt_trans slot (by decide)
  have ok : arity t (.hide a i) = true := Bool.and_eq_true_iff.mpr ⟨src,decide_eq_true slot⟩
  refine ⟨Small.single (by simp [Row.small,index_word src fit,lt]),?_⟩
  rw [hideRows,readNodes,ite_eq_left (Or.inr (Or.inr rfl))]
  exact ite_eq_left ok

def Factored (pin cert : Bytes) (t : Table) (g : Grants) (a b s i z n : Nat) :=
  let u := add t (.hide a i)
  ∃ l r p q,
    Accepted l p (goal u g a t.size s) 0 2 ∧
    Accepted r q (goal u g t.size b s) z (n+1) ∧
    l.length = pin.length+13 ∧ r.length = pin.length+13 ∧
    p.length = pin.length+56 ∧ q.length = cert.length+26

theorem factor_bytes (old : Accepted pin cert (goal t g a b s) z n)
    (slot : i < 64) (free : absent t b i)
    (fit : (goal t g a b s).rows + (n+3) ≤ cap) :
    Factored pin cert t g a b s i z n := by
  have h := old.proof
  have sc := (request_good old.subject).1
  have small : t.size ≤ cap := Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_right ..))
    (Nat.le_trans (Nat.le_add_right ..) fit)
  obtain ⟨sm,ex⟩ := hide_append (t := t) (a := a) sc.domain slot small
  let u := add t (.hide a i)
  have size : u.size = t.size+1 := Array.size_push _
  have le : u.size+n ≤ cap := Nat.le_trans (Nat.add_le_add
    (by rw [size]; exact Nat.succ_le_succ (Nat.le_add_right ..))
    (Nat.le_add_right ..)) fit
  have bound := Nat.le_trans (Nat.le_add_right ..) le
  have hidden : hd u t.size = .hide a i := by unfold u; rw [hd,new_peek]
  have mid : formula u t.size = true := by rw [formula,hidden]
  have src := formula_mono ex sc.domain
  have dst := formula_mono ex sc.observation
  have fresh : absent u b i := by
    rw [absent,fr,show peek u b = peek t b from keep_cell ex (formula_lt sc.observation)]
    exact free
  obtain ⟨l,hl,len⟩ := repin old.subject sm ex src mid bound
  obtain ⟨r,hr,ren⟩ := repin old.subject sm ex mid dst bound
  have room : (goal u g t.size b s).rows + (n+1+1) ≤ cap := by
    change u.size+g.size+1+(n+1+1) ≤ cap
    rw [size,Nat.succ_add,Nat.succ_add]
    exact fit
  have left : (goal u g a t.size s).rows + (2+1) ≤ cap :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.succ_le_succ h.positive)) _) room
  obtain ⟨p,hp⟩ := (hide_left (g := g) src hidden slot bound).pack hl left
  obtain ⟨q,hq⟩ := ((h.weaken old.subject ex le).hide dst hidden slot fresh le).pack hr room
  change l.length = pin.length + 13 at len
  change r.length = pin.length + 13 at ren
  refine ⟨l,r,p,q,hp,hq,len,ren,?_,?_⟩
  · rw [hp.bytes,len,Nat.add_comm 4,Nat.add_assoc,Nat.add_assoc]
  rw [hq.bytes,old.bytes,ren,Nat.mul_succ 13 (n+1),← Nat.add_assoc 4 pin.length,
    ← Nat.add_assoc,Nat.add_right_comm _ 13 (13*(n+1)),Nat.add_assoc]

theorem link_bytes {l r p q : Bytes} {y : Nat}
    (left : Accepted l p (goal v g a c s) z n)
    (right : Accepted r q (goal v g c b s) y k)
    (req : request pin = some (goal t g a b s))
    (sm : Small ds) (read : readNodes t ds = some (v,[]))
    (fit : (goal t g a b s).rows + (ds.length+(n+k+1)+1) ≤ cap) :
    ∃ out, Accepted pin out (goal t g a b s) (union z y) (ds.length+(n+k+1)) ∧
      out.length + (4 + pin.length + 13*ds.length) = p.length + q.length := by
  have bound : v.size + (n+k) ≤ cap := by
    rw [read_size read,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_succ_of_le (Nat.le_add_right ..))
      (Nat.le_succ_of_le (Nat.add_le_add_left (Nat.le_succ _) _))) fit
  have vfit := Nat.le_trans (Nat.le_add_right ..) bound
  have sc := (request_good req).1
  obtain ⟨mid,hm,len⟩ := repin req sm read (formula_mono read sc.domain)
    (formula_mono read sc.observation) vfit
  have room : (goal v g a b s).rows + (n+k+1+1) ≤ cap := by
    change v.size + g.size + 1 + (n+k+1+1) ≤ cap
    rw [read_size read,Nat.add_right_comm t.size,Nat.add_right_comm _ ds.length,
      Nat.add_assoc _ ds.length]
    exact fit
  obtain ⟨_,cut,size⟩ := cut_bytes left right hm room
  obtain ⟨out,h⟩ := (cut.proof.contract sm read).pack req fit
  refine ⟨out,h,?_⟩
  rw [← size,h.bytes,cut.bytes,len,← Nat.add_assoc 4 pin.length,
    Nat.add_assoc ds.length,Nat.mul_add,← Nat.add_assoc (4+pin.length)]

theorem factor_flat {i : Nat} (old : Accepted pin cert (goal t g a b s) z n)
    (slot : i < 64) (free : absent t b i)
    (fit : (goal t g a b s).rows + (n+6) ≤ cap) :
    Factored pin cert t g a b s i z n ∧
    ∃ out, Accepted pin out (goal t g a b s) z (n+5) ∧ out.length = cert.length+65 := by
  have f := factor_bytes old slot free
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (by decide : 3 ≤ 6) _) _) fit)
  refine ⟨f,?_⟩
  obtain ⟨_,_,_,_,l,r,_⟩ := f
  have small : t.size ≤ cap := Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_right ..))
    (Nat.le_trans (Nat.le_add_right ..) fit)
  obtain ⟨sm,ex⟩ := hide_append (t := t) (a := a) (request_good old.subject).1.domain slot small
  have len : (hideRows a i).length+(2+(n+1)+1) = n+5 := by
    change 1 + (2+(n+1)+1) = n+5
    rw [Nat.add_comm 2,Nat.add_comm 1]
  obtain ⟨out,h,_⟩ := link_bytes l r old.subject sm ex (by rw [len]; exact fit)
  rw [len] at h
  refine ⟨out,h,?_⟩
  rw [h.bytes,old.bytes,show n+5+1 = n+1+5 by rfl,Nat.mul_add,← Nat.add_assoc]

end OathKernel
