import Oath.X64.LLVM.Dispatch
import Oath.X64.LLVM.Contract

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value Image Jump preserve keep)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {f : File} {m : ByteMap}

def BoundHost (b : World) (h : Host) := h.tls = b.tls ∧ h.setjmp = b.setjmp

theorem Memory.slots (geo : Layout b) (host : BoundHost b h) (mem : Memory b f.cells m)
    (jump : f.lookup 0x488 64 = some d) (code : f.lookup 0x430 32 = some (.word (.lit k)))
    (idle : f.lookup 0x434 8 = some (.word (.lit 0))) (small : k ≤ 21) :
    ∃ x, Holds b x d ∧ h.slots.read m = some ⟨x,false,k⟩ := by
  obtain ⟨x,rx,hx,_⟩ := mem.lookup jump
  obtain ⟨a,ra,ha,_⟩ := mem.lookup idle
  obtain ⟨v,rv,hv,_⟩ := mem.lookup code
  rw [geo.placed _ (by decide) (by decide)] at rx ra rv
  change a = 0 at ha
  change v = k at hv
  subst a v
  refine ⟨x,hx,?_⟩
  have ok : h.slots.valid = true := by rw [Host.slots,host.1]; exact geo.tls
  rw [TrapSlots.read]
  simp only [guard,ite_eq_left ok,bind,pure,Option.bind]
  rw [Host.slots,host.1]
  change m.load (b.tls+0x488) 8 = some x at rx
  change m.load (b.tls+0x434) 1 = some 0 at ra
  change m.load (b.tls+0x430) 4 = some k at rv
  simp only [rx,ra,rv,small,show 0 ≤ 1 by decide,and_self,ite_true]
  rfl

theorem Memory.unwind (geo : Layout b) (host : BoundHost b h) (mem : Memory b cs m)
    (tag : k < 15) (effects : Nat × Nat) :
    ∃ u, Replay.unwind h m k effects = some u ∧ Memory b (Target.unwound cs k) u := by
  have step {cs : List Target.Cell} {m : ByteMap} (mem : Memory b cs m) (i w v d)
      (pos : 0 < i) (limit : i ≤ 0x5d8) (alloc : File.allocated i w) (width : Width w)
      (den : Holds b (v%2^w) d) :
      ∃ u, m.store (h.tls+i.toNat) (w/8) v = some u ∧ Memory b (Target.store cs ⟨i,w,d⟩) u := by
    rw [host.1,← geo.placed _ pos limit]
    exact mem.store geo alloc width den
  obtain ⟨m₁,jump,a⟩ := step mem 0x488 64 0 .unknown (by decide) (by decide) (by decide)
    (.inr (.inr (.inr rfl))) trivial
  obtain ⟨m₂,wire,a⟩ := step a 0x430 32 (Trap.code k) (.word (.lit (Trap.code k))) (by decide) (by decide)
    (by decide) (.inr (.inr (.inl rfl))) (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Trap.bound tag) (by decide)))
  obtain ⟨m₃,depth,a⟩ := step a 0x5c8 32 effects.1 .unknown (by decide) (by decide) (by decide)
    (.inr (.inr (.inl rfl))) trivial
  obtain ⟨m₄,diag,a⟩ := step a 0x30 8 effects.2 .unknown (by decide) (by decide) (by decide)
    (.inl rfl) trivial
  change m.store (h.tls+0x488) 8 0 = some m₁ at jump
  change m₁.store (h.tls+0x430) 4 (Trap.code k) = some m₂ at wire
  change m₂.store (h.tls+0x5c8) 4 effects.1 = some m₃ at depth
  refine ⟨m₄,?_,a⟩
  simp only [Replay.unwind,bind,Option.bind,jump,wire,depth]
  exact diag

theorem keep_saved (i : GP) : keep i.val = true ↔ i ∈ Regs.saved := by
  rw [keep,List.any_eq_true]
  exact ⟨fun ⟨j,h,e⟩ => (Fin.ext (Nat.eq_of_beq_eq_true e) : j = i) ▸ h,
    fun h => ⟨_,h,(Nat.beq_eq_true_eq ..).mpr rfl⟩⟩

theorem preserve_twice (xs : Target.Bank) : preserve xs = preserve (preserve xs) := by
  funext i
  simp only [preserve]
  cases keep i <;> rfl

def savedGP (sp : Int) (xs : Target.Bank) := fun i =>
  if i == 4 then Value.stack sp else preserve xs i

theorem preserved (gp : BankOK b f.gp r) : BankOK b (savedGP f.sp f.regs) r := by
  intro i
  obtain ⟨x,hit,den⟩ := gp i
  refine ⟨x,hit,?_⟩
  simp only [File.gp] at den
  simp only [savedGP,preserve]
  split
  · next eq => rw [ite_eq_left eq] at den; exact den
  · next ne =>
    rw [ite_eq_right ne] at den
    split
    · exact den
    · trivial

theorem resumed {k : Continuation} (gp : BankOK b (savedGP sp xs) k.saved)
    (v : Volatile) (m : Machine) (again : Bool) :
    BankOK b (fun i => if i == 4 then .stack sp else
      if i == 0 then .word (.lit again.toNat) else preserve xs i) (k.resume m again v).core.regs := by
  intro i
  obtain ⟨x,hit,den⟩ := gp i
  by_cases ax : i = GP.rax
  · subst i; cases again <;> exact ⟨_,rfl,rfl⟩
  by_cases stack : i = GP.rsp
  · subst i; exact ⟨x,hit,den⟩
  have ne : i.val ≠ 0 := fun h => ax (Fin.ext h)
  have diff : i.val ≠ 4 := fun h => stack (Fin.ext h)
  simp only [savedGP,Nat.beq_eq_true_eq,diff,ne,ite_false] at den ⊢
  by_cases yes : SysV.contains Regs.saved i = true
  · exact ⟨x,(Continuation.resumed_saved _ _ _ (SysV.member.mp yes)).trans hit,den⟩
  · have no : ¬keep i.val = true := fun valid => yes (SysV.member.mpr ((keep_saved _).mp valid))
    simp only [Continuation.resume,ax,stack,yes,ite_false,preserve,no]
    exact ⟨_,rfl,trivial⟩

def Related (b : World) (f : File) (s : Replay.State) :=
  s.done = false ∧ Rel b s.saved s.serial f s.cpu

def Replies (b : World) (n : Nat) (f : File) (response : Option Replay.State) :=
  ∃ t, response = some t ∧ t.serial = n ∧ Related b f t

theorem recover {s : Replay.State} (host : BoundHost b h) (geo : Layout b)
    (mem : Memory b f.cells s.cpu.core.mem) (mx : MXCSR.valid s.cpu.mxcsr = true)
    (saved : Saved b s.saved f.jump) (serial : f.serial = s.serial) (live : s.done = false)
    (ok : Target.recover f k = some u) : Replies b s.serial u (Replay.recover h s k) := by
  obtain ⟨j,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,read,pc,buf,pos,keep,bank⟩ := saved j get
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at rest
  split at rest <;> try contradiction
  rename_i valid
  obtain ⟨_,tag,_,_,_,jump,code,idle⟩ := valid
  cases rest
  obtain ⟨p,hp,tls⟩ := mem.slots geo host jump code idle (by decide)
  have same : p = q.buffer := (show p = _ from (hp : p = _)).trans buf.symm
  have fire : q.fire ⟨p,false,0⟩ k = some ⟨0,true,Trap.code k⟩ := ite_eq_left ⟨rfl,same,pos,tag⟩
  obtain ⟨m,st,bytes⟩ := mem.unwind geo host tag (h.cleanup s.calls)
  simp only [Replies,Replay.recover,read,tls,fire,st,bind,pure,Option.bind,Option.some.injEq]
  rw [read] at saved
  refine ⟨_,rfl,rfl,live,geo,pc,?_,fun _ => trivial,unknown _ _,mx,bytes,saved,serial⟩
  have gp : BankOK b (savedGP j.sp j.regs) q.saved := by unfold savedGP; rw [← keep]; exact bank
  have back := resumed (k := q) gp (h.volatile s.calls) s.cpu true
  rw [← keep] at back
  exact back

end Oath.X64.LLVM.Arch
