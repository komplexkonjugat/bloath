import OathKernel.FanHeads

namespace OathKernel.Fan

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

def steps (n : Nat) := (n+1)*2+n

theorem steps_eq (n : Nat) : steps n = extra n := by
  rw [steps,Nat.succ_mul,extra,Nat.mul_succ n 2,Nat.add_comm (n*2),Nat.add_assoc]

def Measurement (t : Table) (old new : Bytes) (f l r : Nat) :=
  ∃ n ds v g b rs out pin p q, f = n+1 ∧ TreeOf v g b n ∧
    readNodes t ds = some (v,[]) ∧ ds.length = steps n ∧ AllCalled v g n b rs out ∧
    (∀ i, i ≤ n → ∃ first last : Call, last.slot = i ∧ Demanded rs [first,last]) ∧
    Accepted pin p (goal v #[] 0 b 1) 0 (562+steps n) ∧
    Accepted pin q (goal v #[] 0 b 1) 0 (790+steps n) ∧
    p.length+new.length = q.length+old.length ∧ p.length = l ∧ q.length = r

theorem swap {src old new : Bytes} {t : Table} {n : Nat}
    (ctx : Context t) (sz : t.size = 57) (l : n < 64)
    (a : Accepted src old (goal t #[] 0 56 1) 0 562)
    (b : Accepted src new (goal t #[] 0 56 1) 0 790) :
    Measurement t old new (n+1) (6+13*(57+extra n+1+(562+steps n+1)))
      (6+13*(57+extra n+1+(790+steps n+1))) := by
  obtain ⟨ds,v,g,x,sm,read,len,c,tree⟩ := heads ctx sz l
  obtain ⟨rs,out,paths⟩ := tree.calls c l
  obtain ⟨pin,req,_⟩ := repin a.subject sm read c.truth tree.typed (Nat.le_trans c.bound (by decide))
  have size : (goal v #[] 0 x 1).rows = 57+extra n+1 := by
    change v.size + 0 + 1 = _
    rw [read_size read,sz,len]
  have fit (k : Nat) (h : k = 562 ∨ k = 790) :
      (goal v #[] 0 x 1).rows + (([] : List Row).length+(0+k+((n+1)*2+n))+1) ≤ cap := by
    have a1 : k ≤ 790 := by rcases h with rfl|rfl <;> decide
    have a2 : (n+1)*2+n ≤ 192 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ l) (Nat.le_of_lt l)
    rw [size,List.length_nil,Nat.zero_add,Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ (extra_le l))
      (Nat.succ_le_succ (Nat.add_le_add a1 a2))) (by decide)
  obtain ⟨_,first,last,_,_,_,path⟩ := paths.2 0 (Nat.zero_le _)
  obtain ⟨_,p,q,hp,hq,eq⟩ := replace_bytes_used .empty a b read path req
    (ps := []) (by simp [Small]) rfl fit
  simp only [List.length_nil,Nat.zero_add] at hp hq
  refine ⟨n,ds,v,g,x,rs,out,pin,p,q,rfl,tree,read,len.trans (steps_eq n).symm,paths,
    ?_,hp,hq,eq,?_,?_⟩
  · intro j le
    obtain ⟨_,f,r,_,e,_,u⟩ := paths.2 j le
    exact ⟨f,r,e,u.demanded⟩
  · rw [hp.size,size]; rfl
  rw [hq.size,size]; rfl

end OathKernel.Fan
