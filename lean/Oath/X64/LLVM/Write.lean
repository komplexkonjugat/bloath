import Oath.X64.LLVM.Relation

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

def Core (b : World) (c : Option Continuation) (n : Nat) (m : Machine) (f : File)
    (op : Effect State) := ∃ s, op = .ok s ∧ Rel b c n f {m with core := s}

theorem Rel.set (rel : Rel b c n f m) (i : GP) (ne : i.val ≠ 4)
    (new : (m.core.regs.write i w x h).value i = some v) (den : Holds b v.toNat d) :
    Rel b c n (f.set i.val d) {m with core := m.core.put i x w h} := by
  refine {rel with gp := ?_}
  intro j
  change ∃ v, (m.core.regs.write i w x h).value j = some v ∧ _
  by_cases eq : i = j
  · subst j
    exact ⟨_,new,by simp only [File.gp,File.set,Nat.beq_eq_true_eq,ne,ite_false,ite_true]; exact den⟩
  · rw [Regs.write_other _ eq]
    have diff : j.val ≠ i.val := fun e => eq (Fin.ext e.symm)
    simp only [File.gp,File.set,Nat.beq_eq_true_eq,diff,ite_false]
    simpa only [File.gp,Nat.beq_eq_true_eq] using rel.gp j

theorem patch {i : GP} {r : Regs} (old : r.value i = some u)
    (x : Nat) (small : w < 32) (high : h = true → w = 8) :
    ∃ v, (r.write i w x h).value i = some v ∧ v.toNat =
      (((Regs.zero.write GP.rax 64 u.toNat).write GP.rax w (x%2^w) h).read GP.rax).getD 0 := by
  have no := Nat.not_le_of_lt small
  simp only [Regs.read,Regs.write,Regs.set_same,ite_eq_right no,old,Option.map_some,
    show 64 ≥ 32 by decide,ite_true,Nat.mod_eq_of_lt u.toNat_lt,Nat.toUInt64_eq,UInt64.ofNat_toNat]
  cases h
  · simp only [Bool.false_eq_true,ite_false,Regs.splice,Nat.mod_mod]
    refine ⟨_,rfl,?_⟩
    simp only [Option.getD_some,Nat.div_one,Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  · rw [high rfl]
    simp only [ite_true,show (2:Nat)^8 = 256 from rfl,Nat.mod_mod]
    refine ⟨_,rfl,?_⟩
    simp only [Option.getD_some,ite_eq_right Bool.false_ne_true,Nat.div_one,Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

theorem Rel.put (rel : Rel b c n f m) (hit : f.put i w h v = some u)
    (den : Holds b (x%2^w) v) :
    Core b c n m u (m.core.write (.reg i w h) x) := by
  have orig := hit
  rw [File.put] at hit
  simp only [guard,Nat.beq_eq_true_eq] at hit
  split at hit <;> try contradiction
  rename_i size
  obtain ⟨ne,lt,width,hi⟩ := size
  let j : GP := ⟨i,lt⟩
  refine ⟨m.core.put j x w h,?_,?_⟩
  · unfold State.write
    simp only [State.index,dite_eq_left lt,bind,Except.bind,pure,Except.pure]; rfl
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit
  · next big =>
    subst w
    cases hit
    exact rel.set j ne (Regs.write64 ..) den
  · next a =>
    split at hit
    · next eq =>
      subst w
      obtain ⟨_,low,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      have small := Nat.mod_lt x (by decide : 0 < 2^32)
      have le := Nat.lt_trans small (by decide : 2^32 < 2^64)
      have val := narrow rel.layout den le low
      rw [Nat.mod_mod] at val
      refine rel.set j ne (v := (x%2^32).toUInt64) ?_ ?_
      · rw [Regs.write,Regs.set_same,ite_eq_left (Nat.le_refl _)]
      · change Holds _ (x%2^32%2^64) _
        rw [Nat.mod_eq_of_lt le]; exact val
    · next d =>
      have sm : w < 32 := by rcases width with rfl|rfl|rfl|rfl <;> first | contradiction | decide
      unfold File.patch at hit
      cases v <;> try contradiction
      rename_i y _
      cases prev : f.regs i <;> rw [prev] at hit <;> try contradiction
      rename_i old
      have parts := File.splice orig sm prev
      obtain ⟨p,hp,value⟩ := rel.gp j
      change Holds _ _ (if i == 4 then .stack f.sp else f.regs i) at value
      simp only [Nat.beq_eq_true_eq,ne,ite_false,prev] at value
      obtain ⟨z,put,bit⟩ := patch hp x sm hi
      have word : Holds b z.toNat (u.regs i) := by
        rw [parts]
        change z.toNat = _
        rw [Expr.eval,Expr.lower,← show x%2^w = y.eval b.arg from den,Nat.mod_mod,
          ← show p.toNat = old.eval b.arg from value]
        exact bit
      cases hit
      simp only [File.set,Nat.beq_eq_true_eq,ite_true] at word
      exact rel.set j ne put word

theorem Rel.save (rel : Rel b c n f m) (hit : f.save p w d = some u)
    (addr : Holds b y p) (den : Holds b (x%2^w) d) : Core b c n m u (m.core.store y w x) := by
  obtain ⟨i,slot,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard] at hit
  split at hit <;> try contradiction
  rename_i ok
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,_,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  obtain ⟨t,st,mem⟩ := rel.mem.store rel.layout ok.1 ok.2 den
  refine ⟨{m.core with mem := t},by rw [State.store,slot_addr addr slot,st]; rfl,
    rel.layout,rel.pc,rel.gp,rel.vec,rel.flags,rel.mx,mem,?_,rel.serial⟩
  dsimp only
  split
  · intro j h; contradiction
  · exact rel.jump

theorem Rel.write (rel : Rel b c n f m) (hit : f.write dst d = some u)
    (den : Holds b (x%2^dst.width) d) : Core b c n m u (m.core.write dst x) := by
  cases dst <;> try contradiction
  · exact rel.put hit den
  · obtain ⟨_,ptr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,addr,ok,_⟩ := rel.pointer ptr
    unfold State.write
    dsimp only
    rw [addr]
    exact rel.save hit ok den

theorem Rel.adjust (rel : Rel b c n f m) (hit : f.adjust k = some u)
    (eq : x%2^64 = ptr b.sp (f.sp+k)) :
    Rel b c n u {m with core := m.core.put GP.rsp x} := by
  rw [File.adjust] at hit
  simp only [guard] at hit
  split at hit <;> try contradiction
  cases hit
  refine {rel with gp := ?_, mem := {rel.mem with cells := ?_}}
  · intro i
    change ∃ y, (m.core.regs.write GP.rsp 64 x).value i = some y ∧ _
    by_cases same : GP.rsp = i
    · subst i; exact ⟨_,Regs.write64 ..,eq⟩
    · rw [Regs.write_other _ same]
      have ne : i.val ≠ 4 := fun h => same (Fin.ext h.symm)
      simp only [File.gp,Nat.beq_eq_true_eq,ne,ite_false]
      simpa only [File.gp,Nat.beq_eq_true_eq,ne,ite_false] using rel.gp i
  · exact fun cell mem => rel.mem.cells _ (List.mem_filter.mp mem).1

theorem Rel.push (rel : Rel b c n f m) (i : GP) (hit : f.push i.val = some u) :
    Core b c n m u (m.core.single .push (.reg i.val 64)) := by
  obtain ⟨r,adj,save⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,read,val,small⟩ := rel.reg i
  let p := ptr b.sp (f.sp + -8)
  have move := rel.adjust adj (x := p) (Nat.mod_eq_of_lt (ptr_lt ..))
  have sp : r.sp = f.sp + -8 := by
    rw [File.adjust] at adj
    simp only [guard] at adj
    split at adj <;> cases adj; rfl
  rw [sp] at save
  have den : Holds b (x%2^64) (f.gp i.val) := by rw [Nat.mod_eq_of_lt small]; exact val
  have st := move.save save (y := p) rfl den
  have loc : Word.wrap 64 (↑(ptr b.sp f.sp) - 8) = p := by
    rw [Int.sub_eq_add_neg,ptr_add]
  unfold State.single
  dsimp only
  unfold State.source State.read
  simp only [State.gp,State.index,dite_eq_left i.isLt,
    Fin.eta,read,need,bind,Except.bind,State.push,rel.sp,loc]
  exact st

theorem Rel.pop (rel : Rel b c n f m) (hit : f.pop i = some u) :
    Core b c n m u (m.core.pop (.reg i 64)) := by
  obtain ⟨v,load,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,adj,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,read,val,small⟩ := rel.load (p := ptr b.sp f.sp) (v := .stack f.sp) rfl load
  have top : (ptr b.sp f.sp + 8)%2^64 = ptr b.sp (f.sp+8) := by
    rw [← ptr_add,Word.wrap]
    have eq := Int.natCast_emod (ptr b.sp f.sp + 8) (2^64)
    rw [Int.natCast_add] at eq
    exact congrArg Int.toNat eq
  have step := (rel.adjust adj top).put hit (x := x) (by rw [Nat.mod_eq_of_lt small]; exact val)
  simp only [State.pop,State.gp,rel.sp,need,bind,Except.bind,read]
  exact step

end Oath.X64.LLVM.Arch
