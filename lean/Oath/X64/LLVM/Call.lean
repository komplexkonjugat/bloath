import Oath.X64.LLVM.Respond

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {f : File} {s : Replay.State} {m : Machine}
  {os : List Operand} {edge : Edge}

theorem relative (ok : Target.direct pc os = some p) :
    ∃ x w, os = [.rel x w] ∧ p = Word.wrap 64 (pc + Word.signed w x) := by
  match os with
  | [a] => cases a <;> cases ok; exact ⟨_,_,rfl,rfl⟩
  | [] => contradiction
  | a::_::_ => cases a <;> contradiction

theorem indirect (ok : Target.slotPC m.core.pc os = some p)
    (got : m.core.mem.load p 8 = some dest) :
    ∃ a, os = [a] ∧ m.core.target a = .ok dest := by
  match os with
  | [a] =>
    cases a <;> try contradiction
    unfold Target.slotPC at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i valid
    obtain ⟨rip,idx,rfl⟩ := valid
    cases ok
    refine ⟨_,rfl,?_⟩
    unfold State.target State.read
    simp only [State.address,rip,idx,ite_true,State.component,bind,pure,
      Except.bind,Except.pure,Int.natCast_zero,Int.zero_mul,Int.add_zero]
    exact congrArg (need .read) got
  | [] => contradiction
  | a::_::_ => cases a <;> contradiction

def destination (h : Host) : Edge → Nat
  | .call p => p
  | _ => h.setjmp

theorem callee (host : BoundHost b h) (r : Rel b c n f m)
    (ok : Target.matchesCall f.pc os edge = true)
    (req : Target.service b.image f edge = some u) :
    ∃ a, os = [a] ∧ m.core.target a = .ok (destination h edge) := by
  cases edge <;> try contradiction
  case call =>
    obtain ⟨_,_,rfl,rfl⟩ := relative (of_decide_eq_true ok)
    exact ⟨_,rfl,by unfold State.target; dsimp only; rw [r.pc]; rfl⟩
  case indirect p =>
    have slot := of_decide_eq_true (show decide (Target.slotPC f.pc os = some p) = true from ok)
    rw [← r.pc] at slot
    unfold Target.service at req
    simp only [guard] at req
    split at req <;> try contradiction
    exact indirect (m := m) slot ((r.mem.got p (by assumption)).trans (congrArg some host.2.symm))

-- A CALL stores its own fall-through address below every live spill.
-- Re-read those bytes in the contract's near-return operation.
theorem Rel.frame (r : Rel b c n f m) (small : f.pc < 2^64)
    (alloc : File.allocated (f.sp-8) 64) (neg : f.sp-8 < 0)
    (free : (f.cells.all fun x => f.sp ≤ x.addr) = true)
    (adj : ptr b.sp (f.sp-8)+8 = ptr b.sp f.sp) (target : m.core.target a = .ok dst) :
    ∃ z next, m.core.single .call a = .ok z ∧ z.pc = dst ∧ z.ret 0 = .ok next ∧
      next.mem = z.mem ∧ Rel b c n f {m with core := next} := by
  let p := ptr b.sp (f.sp-8)
  have addr : b.addr (f.sp-8) = p := ite_eq_left neg
  have loc : Word.wrap 64 (↑(ptr b.sp f.sp) - 8) = p := by
    rw [Int.sub_eq_add_neg,ptr_add]; rfl
  have width : Width 64 := .inr (.inr (.inr rfl))
  obtain ⟨mem,st,read⟩ := write_bytes (r.mem.writable _ _ alloc width) f.pc
  have bytes : Memory b f.cells mem := by
    refine ⟨ByteMap.store_exec st r.mem.text,(apart_load st (r.layout.outside _ _ alloc)).trans
      r.mem.ret,fun q v => (apart_load st (r.layout.got q v _ _ alloc)).trans (r.mem.got q v),
      fun _ _ i w => keep_rw st (r.mem.writable _ _ i w),?_⟩
    intro x hit
    obtain ⟨old,v,hv,rest⟩ := r.mem.cells x hit
    have sep : f.sp-8 + ((64/8 : Nat) : Int) ≤ x.addr := by
      rw [show ((64/8 : Nat) : Int) = 8 by decide,Int.sub_add_cancel]
      exact of_decide_eq_true (List.all_eq_true.mp free _ hit)
    exact ⟨old,v,(apart_load st (r.layout.separate _ _ _ _ old alloc (.inr sep))).trans hv,rest⟩
  rw [addr] at st read
  change mem.load p 8 = some (f.pc%2^64) at read
  rw [Nat.mod_eq_of_lt small] at read
  let z : State := {m.core.put GP.rsp p with pc := dst,mem}
  let next : State := {z.put GP.rsp (ptr b.sp f.sp) with pc := f.pc}
  refine ⟨z,next,?_,rfl,?_,rfl,{r with pc := rfl,mem := bytes,gp := ?_}⟩
  · unfold State.single
    simp only [target,bind,pure,Except.bind,Except.pure,State.push,State.gp,r.sp,need,
      loc,State.store,State.put,r.pc,st]
    rfl
  · have sp : z.regs.read GP.rsp = some p := SysV.read_sp _ (ptr_lt ..)
    change p+8 = ptr b.sp f.sp at adj
    have load : z.load p 64 = .ok f.pc := congrArg (need .read) read
    simp only [State.ret,State.gp,sp,need,bind,Except.bind,load,adj]
    rfl
  · intro i
    by_cases eq : GP.rsp = i
    · subst i
      exact ⟨_,Regs.write64 ..,Nat.mod_eq_of_lt (ptr_lt ..)⟩
    · simp only [next,z,State.put,Regs.write_other _ eq]
      exact r.gp i

theorem Rel.call (host : BoundHost b h) (live : s.done = false)
    (r : Rel b s.saved s.serial f s.cpu) (l : Line)
    (pc : f.pc = l.pc+l.inst.length) (small : f.pc < 2^64)
    (ok : Target.call b.image f l.edge os = some u) :
    ∃ z, s.cpu.core.dispatch .call os = .ok z ∧
      Replies b s.serial u (Replay.service b.image h l {s with cpu := {s.cpu with core := z}}) := by
  simp only [Target.call,guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨dest,align,lo,hi,alloc,neg,free⟩ := valid
  obtain ⟨_,_,req⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,rfl,target⟩ := callee host r dest req
  obtain ⟨pre,adj⟩ := r.layout.call _ lo hi (of_decide_eq_true align)
  obtain ⟨z,next,op,atSite,ret,mem,rel⟩ := r.frame small alloc neg free adj target
  obtain ⟨x,read,arg,_⟩ := rel.reg GP.rdi
  have good : SysV.beforeCall (ptr b.sp f.sp) = true ∧ next.pc = l.pc+l.inst.length :=
    ⟨pre,rel.pc.trans pc⟩
  have sp : next.regs.read GP.rsp = some (ptr b.sp f.sp) := rel.sp
  change next.regs.read GP.rdi = some x at read
  refine ⟨z,op,?_⟩
  simp only [Replay.service,ret,Except.toOption,bind,Option.bind,sp,guard,ite_eq_left good,pure,read]
  cases kind : l.edge <;> rw [kind] at req atSite <;> try contradiction
  case call => exact direct_service host rel mem live arg atSite req
  case indirect =>
    unfold Target.service at req
    simp only [guard] at req
    split at req <;> try contradiction
    exact capture host rel mem live lo arg atSite (by assumption) req

end Oath.X64.LLVM.Arch
