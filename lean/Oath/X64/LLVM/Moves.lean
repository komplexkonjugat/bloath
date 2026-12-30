import Oath.X64.LLVM.BitOps

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value location)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

theorem Rel.copy (r : Rel b c n f m) (ok : f.copy zx d a = some u) :
    Core b c n m u (m.core.pair (if zx then .movzx else .mov) d a) := by
  unfold File.copy at ok
  cases zx <;> simp only [guard,Bool.false_eq_true,ite_true,ite_false] at ok ⊢
  all_goals
    split at ok <;> try contradiction
    rename_i valid
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,read,put⟩ := Option.bind_eq_some_iff.mp next
  · obtain ⟨x,hit,den,small⟩ := r.src valid read
    unfold State.pair
    dsimp only
    rw [hit]
    exact r.write put (x := x) (by rw [Nat.mod_eq_of_lt small]; exact den)
  · obtain ⟨x,hit,den,small⟩ := r.loc valid.1 read
    unfold State.pair
    dsimp only
    rw [hit]
    exact r.write put (x := x) (by
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) valid.2))]
      exact den)

theorem Rel.component (r : Rel b c n f m) (ok : f.scalar w (.reg i w) = some x) :
    ∃ v, m.core.component (some i) = .ok v ∧ x.eval b.arg = v%2^w := by
  have hit := (r.num (a := .reg i w) rfl ok).1
  by_cases lt : i < 16
  · obtain ⟨v,read,_⟩ := r.gp ⟨i,lt⟩
    refine ⟨v.toNat,by simp only [State.component,State.index,dite_eq_left lt,bind,Except.bind,
      State.gp,full read,need],?_⟩
    unfold State.read at hit
    simp only [State.gp,State.index,dite_eq_left lt,bind,Except.bind,Regs.read,read,
      Option.map_some,Bool.false_eq_true,ite_false,Nat.div_one,need,Except.ok.injEq] at hit
    exact hit.symm
  · unfold State.read at hit
    simp only [State.index,dite_eq_right lt,bind,Except.bind] at hit
    contradiction

theorem addr_low (le : w ≤ 64) (x y k : Nat) :
    Word.wrap 64 (↑x + ↑y*↑k + 0)%2^w = (x%2^w + y%2^w*k)%2^w := by
  rw [Int.add_zero,← Int.natCast_mul,← Int.natCast_add,Nat.mod_add_mod,
    ← Nat.add_mod_mod x (y%2^w*k),Nat.mod_mul_mod,Nat.add_mod_mod]
  have eq : Word.wrap 64 (↑(x+y*k)) = (x+y*k)%2^64 :=
    congrArg Int.toNat (Int.natCast_emod _ _).symm
  rw [eq,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]

theorem Rel.lea (r : Rel b c n f m) (ok : f.lea d addr = some u) :
    Core b c n m u (m.core.pair .lea d (.mem addr size)) := by
  simp only [File.lea,guard] at ok
  unfold State.pair
  dsimp only
  split at ok
  · split at ok <;> try contradiction
    rename_i width
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,get,put⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨x,hit,den,lt⟩ := r.pointer get
    rw [hit]
    exact r.write put (x := x) (by rw [width,Nat.mod_eq_of_lt lt]; exact den)
  · split at ok <;> try contradiction
    rename_i valid
    obtain ⟨rip,off,le⟩ := valid
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨i,idx,rest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨y,iy,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨v,base,put⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q,hq,yv⟩ := r.component iy
    have sum : ∃ p, m.core.component addr.base = .ok p ∧
        v.eval b.arg = (p%2^d.width + q%2^d.width*addr.scale)%2^d.width := by
      cases id : addr.base <;> rw [id] at base
      · cases base
        exact ⟨0,rfl,by rw [Expr.binary_eval,Op.run,Expr.eval,yv,Nat.zero_mod,Nat.zero_add]⟩
      · obtain ⟨x,jx,eq⟩ := Option.bind_eq_some_iff.mp base
        cases eq
        obtain ⟨p,hp,xv⟩ := r.component jx
        exact ⟨p,hp,by rw [Target.scaled_value,xv,yv]⟩
    obtain ⟨p,hp,eq⟩ := sum
    simp only [State.address,rip,Bool.false_eq_true,ite_false,hp,idx,hq,off,bind,Except.bind,pure,
      Except.pure]
    exact r.write put ((addr_low le p q addr.scale).trans eq.symm)

theorem Rel.addSub (r : Rel b c n f m) (ok : f.addSub sub d a = some u) :
    Core b c n m u (bin m.core sub d a) := by
  cases d <;> cases a <;> try exact r.sum ok
  unfold File.addSub at ok
  dsimp only at ok
  split at ok
  · next valid => obtain ⟨rfl,rfl,rfl⟩ := valid; exact r.adjustBy ok
  · exact r.sum ok

theorem Rel.cmov (r : Rel b c n f m) (ok : f.cmov cc d a = some t) :
    ∃ u, t.move.pick b.arg = .run u ∧ Core b c n m u (m.core.pair (.cmov cc) d a) := by
  simp only [File.cmov,guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨_,_,tmp⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp tmp
  obtain ⟨y,put,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨z,other,take⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v,flag,edge⟩ := select_branch r.flags take
  obtain ⟨x,read,den,lt⟩ := r.loc valid.2.1 get
  refine ⟨_,edge,?_⟩
  unfold State.pair
  dsimp only
  rw [read,State.condition,flag]
  cases v
  · simp only [bind,Except.bind,need,Bool.false_eq_true,ite_false,Nat.beq_eq_true_eq]
    unfold File.untaken at other
    split at other
    · next width =>
      obtain ⟨_,lhs,write⟩ := Option.bind_eq_some_iff.mp other
      obtain ⟨p,hit,dv,small⟩ := r.loc valid.1 lhs
      rw [ite_eq_left width,hit]
      exact r.write write (x := p) (by rw [Nat.mod_eq_of_lt small]; exact dv)
    · next width =>
      cases other
      rw [ite_eq_right width]
      exact ⟨_,rfl,r⟩
  · rw [valid.2.2] at lt
    exact r.write put (x := x) (by rw [Nat.mod_eq_of_lt lt]; exact den)

end Oath.X64.LLVM.Arch
