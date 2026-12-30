import Oath.X64.LLVM.Runtime

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value Image Jump preserve)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {f : File} {s : Replay.State} {next : State}

theorem replaceAX {k : Continuation} (gp : BankOK b (savedGP sp xs) k.saved)
    (v : Volatile) (m : Machine) (val : Holds b x.toUInt64.toNat d) :
    BankOK b (fun i => if i == 4 then .stack sp else if i == 0 then d else preserve xs i)
      ((k.resume m false v).core.put GP.rax x).regs := by
  intro i
  change ∃ t, (Regs.write _ GP.rax 64 x).value i = some t ∧ _
  by_cases eq : GP.rax = i
  · subst i; exact ⟨_,Regs.write64 ..,val⟩
  · rw [Regs.write_other _ eq]
    have ne : i.val ≠ 0 := fun h => eq (Fin.ext h.symm)
    simpa only [Nat.beq_eq_true_eq,ne,ite_false] using resumed (k := k) gp v m false i

theorem answer {k : Continuation} (gp : BankOK b f.gp k.saved)
    (v : Volatile) (m : Machine) :
    BankOK b f.clobber.gp ((k.resume m false v).core.put GP.rax (v.gp GP.rax).toNat).regs := by
  intro i
  have result := replaceAX (k := k) (preserved gp) v m (x := (v.gp GP.rax).toNat)
    (d := .unknown) trivial i
  by_cases eq : i.val = 0
  · have same : i = GP.rax := Fin.ext eq
    subst i; exact result
  · simp only [Nat.beq_eq_true_eq,eq,ite_false] at result
    simp only [File.gp,File.clobber,Nat.beq_eq_true_eq]
    exact result

theorem capture (host : BoundHost b h) (r : Rel b s.saved s.serial f {s.cpu with core := next})
    (mem : next.mem = s.cpu.core.mem) (live : s.done = false) (lo : -4088 ≤ f.sp)
    (arg : Holds b x (f.gp 7)) (pc : s.cpu.core.pc = h.setjmp)
    (service : b.image.service site "_setjmp" = true) (ok : Target.capture f = some u) :
    Replies b s.serial u (Replay.respond b.image h (.indirect site) s next (ptr b.sp f.sp) x) := by
  unfold Target.capture at ok
  cases reg : f.gp 7 <;> rw [reg] at ok <;> try contradiction
  rename_i buf
  rw [reg] at arg
  change x = ptr b.sp buf at arg
  subst x
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨_,_,lower,upper,align,jump,code,active⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  obtain ⟨le,mod,room,pos,diff⟩ := r.layout.buffer _ _ lo lower upper align
  obtain ⟨j,parent,read⟩ := r.mem.slots r.layout host jump code active (by decide)
  change j = b.parent at parent
  subst j
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have got : s.cpu.core.mem.load site 8 = some h.setjmp := by
    rw [← mem,host.2]; exact r.mem.got _ service
  change h.slots.read next.mem = _ at read
  have guardOK : b.image.service site "_setjmp" = true ∧ s.cpu.core.pc = h.setjmp ∧
      s.cpu.core.mem.load site 8 = some h.setjmp := ⟨service,pc,got⟩
  unfold Replay.respond
  simp only [Replies,guard,ite_eq_left guardOK,bind,pure,Option.bind,read,
    ne_eq,diff,le,mod,room,true_and]
  let k : Continuation := ⟨ptr b.sp buf,0,next.pc,next.regs⟩
  have bytes : Memory b f.cells s.cpu.core.mem := mem ▸ (show Memory b f.cells next.mem from r.mem)
  refine ⟨_,rfl,rfl,live,r.layout,r.pc,resumed (k := k) (preserved r.gp) _ _ false,
    fun _ => trivial,unknown _ _,r.mx,bytes,?_,r.serial⟩
  intro q hq
  cases hq
  exact ⟨_,rfl,r.pc,rfl,pos,preserve_twice _,preserved r.gp⟩

theorem direct_service (host : BoundHost b h)
    (r : Rel b s.saved s.serial f {s.cpu with core := next})
    (mem : next.mem = s.cpu.core.mem) (live : s.done = false)
    (arg : Holds b x (f.gp 7)) (pc : s.cpu.core.pc = site)
    (ok : Target.service b.image f (.call site) = some u) :
    Replies b s.serial u (Replay.respond b.image h (.call site) s next (ptr b.sp f.sp) x) := by
  have bytes : Memory b f.cells s.cpu.core.mem := mem ▸ (show Memory b f.cells next.mem from r.mem)
  let k : Continuation := ⟨x,0,next.pc,next.regs⟩
  unfold Target.service at ok
  dsimp only at ok
  unfold Replay.respond
  simp only [guard,ite_eq_left pc,bind,pure,Option.bind]
  by_cases tls : b.image.service site "__tls_get_addr" true = true
  · rw [ite_eq_left tls] at ok ⊢
    cases reg : f.gp 7 <;> rw [reg] at ok <;> try contradiction
    rw [reg] at arg
    simp only [guard] at ok
    split at ok <;> try contradiction
    rename_i valid
    cases ok
    rw [show x = _ from (arg : x = _),ite_eq_left valid]
    have val : Holds b h.tls.toUInt64.toNat (.tls 0) := by
      rw [host.1]
      change b.tls%2^64 = ptr b.tls 0
      have size := r.layout.tls
      simp only [TrapSlots.valid,Bool.and_eq_true,decide_eq_true_eq] at size
      have bound : b.tls < 2^64 := Nat.lt_of_le_of_lt (Nat.le_add_right ..) size.1.1.1.1.1.1
      rw [ptr_zero _ bound,Nat.mod_eq_of_lt bound]
    refine ⟨_,rfl,rfl,live,r.layout,r.pc,?_,fun _ => trivial,unknown _ _,r.mx,bytes,r.jump,r.serial⟩
    exact replaceAX (k := k) (preserved r.gp) _ _ val
  · rw [ite_eq_right tls] at ok ⊢
    by_cases blame : (b.image.blame site).isSome = true
    · rw [ite_eq_left blame] at ok ⊢
      cases reg : f.gp 7 <;> rw [reg] at ok <;> try contradiction
      rw [reg] at arg
      cases other : f.gp 6 <;> rw [other] at ok <;> try contradiction
      obtain ⟨y,read,den,_⟩ := r.reg GP.rsi
      change Holds b y (f.gp 6) at den
      change next.regs.read GP.rsi = _ at read
      rw [other] at den
      obtain ⟨_,str,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,str',eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simp only [show x = _ from (arg : x = _),str,read,show y = _ from (den : y = _),str']
      exact ⟨_,rfl,rfl,live,r.layout,r.pc,answer (k := k) r.gp _ _,fun _ => trivial,unknown _ _,
        r.mx,bytes,r.jump,r.serial⟩
    · rw [ite_eq_right blame] at ok ⊢
      cases reg : f.gp 7 <;> rw [reg] at ok <;> try contradiction
      rw [reg] at arg
      obtain ⟨_,record,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,tag,get⟩ := Option.bind_eq_some_iff.mp rest
      simp only [show x = _ from (arg : x = _),record,tag]
      exact recover host r.layout bytes r.mx r.jump r.serial live get

end Oath.X64.LLVM.Arch
