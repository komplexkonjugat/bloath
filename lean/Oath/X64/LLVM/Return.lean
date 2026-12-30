import Oath.X64.LLVM.Call

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value Exit)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {f : File} {m : Machine} {a : ABI}

-- A wrapper may leave the two TLS words alone or reassemble them in
-- a single 64-bit store after resuming from the trap handler.
def Depth (b : World) (mem : ByteMap) :=
  (mem.load (b.tls+0x5c8) 4 = some b.depth ∧ mem.load (b.tls+0x5cc) 4 = some b.upper) ∨
    mem.load (b.tls+0x5c8) 8 = some (Word.bits (· || ·) 64 (b.upper * 2^32) b.depth)

structure Returned (b : World) (h : Host) (a : ABI) (m : Machine) (o : Outcome) : Prop where
  abi : SysV.returned b.start m = true
  depth : Depth b m.core.mem
  outcome : ∃ k x, h.slots.read m.core.mem = some ⟨b.parent,false,k⟩ ∧
    Replay.value a m = some x ∧ TLS.observe ⟨b.parent,false,k⟩ x = some o

theorem Memory.depth (geo : Layout b) (mem : Memory b f.cells bytes) (ok : f.intact) :
    Depth b bytes := by
  rcases ok with ⟨lo,hi⟩|pair
  · obtain ⟨x,l,hx,_⟩ := mem.lookup lo
    obtain ⟨y,r,hy,_⟩ := mem.lookup hi
    rw [geo.placed _ (by decide) (by decide)] at l r
    exact .inl ⟨l.trans (congrArg some hx),r.trans (congrArg some hy)⟩
  · obtain ⟨v,r,hv,_⟩ := mem.lookup pair
    rw [geo.placed _ (by decide) (by decide)] at r
    exact .inr (r.trans (congrArg some hv))

def ret (b : World) (m : Machine) :=
  {m with core := {m.core.put GP.rsp (b.sp+8) with pc := b.resume}}

theorem Layout.align (geo : Layout b) : b.sp+8 < 2^64 ∧ MXCSR.valid b.start.mxcsr = true := by
  have ok := geo.ready
  simp only [SysV.ready,SysV.aligned,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.2⟩

theorem Rel.saved (r : Rel b c n f m) (exit : Exit f a b.arg o) :
    b.start.core.regs.preserved (ret b m).core.regs = true := by
  apply List.all_eq_true.mpr
  intro i mem
  have ne : GP.rsp ≠ i := fun eq => Bool.false_ne_true
    (show SysV.contains Regs.saved GP.rsp = true from SysV.member.mpr (eq.symm ▸ mem))
  have diff : i.val ≠ 4 := fun eq => ne (Fin.ext eq.symm)
  obtain ⟨x,get,den⟩ := r.gp i
  simp only [File.gp,Nat.beq_eq_true_eq,diff,ite_false,exit.saved i mem] at den
  obtain ⟨j,hj,before⟩ := den
  cases (Fin.ext hj : j = i)
  obtain ⟨y,start,_⟩ := Regs.callee_saved
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r.layout.ready).1).2 mem
  cases UInt64.toNat_inj.mp (Option.some.inj ((full start).symm.trans before))
  simp only [ret,State.put,Regs.write_other _ ne,start,get,decide_true,Option.isSome_some]
  rfl

theorem Rel.returned (r : Rel b c n f m) (exit : Exit f a b.arg o) :
    SysV.returned b.start (ret b m) = true := by
  have csr := (Nat.eq_of_beq_eq_true r.mx).trans (Nat.eq_of_beq_eq_true r.layout.align.2).symm
  have sp : (ret b m).core.regs.read GP.rsp = some (b.sp+8) := SysV.read_sp _ r.layout.align.1
  simp only [SysV.returned,r.layout.stack,r.layout.ready,r.layout.ret]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(Nat.beq_eq_true_eq ..).mpr csr⟩,?_⟩
  change b.start.core.returned (ret b m).core b.resume = true
  rw [State.returned,r.layout.stack,sp,r.saved exit]
  simp only [Bool.and_eq_true,Nat.beq_eq_true_eq,ret,true_and]

theorem Rel.result (r : Rel b c n f m) (valid : a.valid = true)
    (read : (if a.vector then f.xmm 0 else f.regs 0).narrow a.width = some (.word x)) :
    Replay.value a (ret b m) = some (x.eval b.arg) := by
  have width := (Bool.and_eq_true_iff.mp valid).1
  rw [Replay.value]
  by_cases vec : a.vector = true
  · rw [ite_eq_left vec] at width read ⊢
    have allowed : [32,64,128].contains a.width = true := by
      simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true] at width ⊢
      exact width.elim Or.inl (fun h => .inr (.inl h))
    rw [SysV.Result.read,ite_eq_left allowed]
    exact congrArg some (low_word (r.vec 0) read)
  · rw [ite_eq_right vec] at width read ⊢
    obtain ⟨v,get,den⟩ := r.gp GP.rax
    rw [SysV.Result.read,ite_eq_left width,ret,State.put,Regs.read,
      Regs.write_other _ (by decide : GP.rsp ≠ GP.rax),get,Option.map_some,
      ite_eq_right Bool.false_ne_true,Nat.div_one]
    exact congrArg some (low_word (a := f.regs 0) den read)

theorem Rel.ret (host : BoundHost b h) (r : Rel b c n f m) (exit : Exit f a b.arg o) :
    m.core.ret 0 = .ok (Arch.ret b m).core ∧ Returned b h a (Arch.ret b m) o := by
  obtain ⟨x,k,read,code,seen⟩ := exit.result
  obtain ⟨wire,jump,active,_,depth⟩ := exit.slots
  rw [code] at wire
  have bound : k ≤ 21 := by
    cases o with
    | normal =>
      have zero : k = 0 := (TLS.normal_iff.mp (seen 0)).2.1
      exact zero ▸ Nat.zero_le _
    | trap tag =>
      have same := code.symm.trans (Target.sentinel exit).2.1
      cases same
      exact Trap.bound (TLS.trap_iff.mp (seen 0)).2.2.2
  obtain ⟨p,hp,tls⟩ := r.mem.slots r.layout host jump wire active bound
  change p = b.parent at hp
  subst p
  refine ⟨?_,r.returned exit,r.mem.depth r.layout depth,k,_,tls,r.result exit.valid read,seen _⟩
  have small := Nat.lt_of_le_of_lt (Nat.le_add_right ..) r.layout.align.1
  have sp := r.sp
  rw [exit.stack,ptr_zero _ small] at sp
  have load : m.core.load b.sp 64 = .ok b.resume := congrArg (need .read) r.mem.ret
  simp only [State.ret,State.gp,sp,need,bind,Except.bind,load]
  rfl

end Oath.X64.LLVM.Arch
