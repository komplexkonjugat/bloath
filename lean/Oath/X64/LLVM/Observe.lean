import Oath.X64.LLVM.Run

/- The return observation is made before RET at the caller's incoming
   RSP. The initial caller return slot is outside the writable interval.
   The one-based code is a separate observation even for a zero result. -/
namespace Oath.X64.LLVM.Target
set_option backward.match.sparseCases false

structure Exit (s : File) (a : ABI) (ρ : Inputs) (out : Outcome) : Prop where
  valid : a.valid = true
  stack : s.sp = 0
  saved : ∀ i ∈ Regs.saved, s.regs i.val = .saved i.val
  parent : s.parent = .parent
  released : s.jump = none
  depth : s.depthOK = true
  reset : s.diagnostic = false
  slots : s.lookup 0x430 32 = some s.code ∧ s.lookup 0x488 64 = some .parent ∧
    s.lookup 0x434 8 = some (.word (.lit 0)) ∧
    (s.caught.isSome = true ∨ s.lookup 0x30 8 = some (.word (.lit 0))) ∧ s.intact
  result : ∃ x n, (if a.vector then s.xmm 0 else s.regs 0).narrow a.width = some (.word x) ∧
    s.code = .word (.lit n) ∧ ∀ outer, TLS.observe ⟨outer,false,n⟩ (x.eval ρ) = some out

theorem observed {s : File} (ok : s.report a = some ans) (ρ : Inputs) :
    Exit s a ρ (ans.eval ρ) := by
  unfold File.report at ok
  simp only [guard] at ok
  split at ok
  · next valid =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Option.isNone_iff_eq_none,
      File.saved,List.all_eq_true] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨width,sp⟩,saved⟩,parent⟩,released⟩,depth⟩,reset⟩,slots⟩ := valid
    refine ⟨width,sp,saved,parent,released,depth,reset,slots,?_⟩
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x,bits,ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [File.bits_eq bits] at hv
    split at ok
    · split at ok <;> try contradiction
      rename_i good
      cases ok
      exact ⟨x,_,hv,good.1,fun _ => TLS.trap_iff.mpr
        ⟨rfl,rfl,by rw [good.2.2]; rfl,good.2.1⟩⟩
    · split at ok <;> try contradiction
      rename_i good
      cases ok
      exact ⟨x,0,hv,good,fun _ => rfl⟩
  · contradiction

theorem sentinel {s : File} (ok : Exit s a ρ (.trap k)) :
    (∃ x, (if a.vector then s.xmm 0 else s.regs 0).narrow a.width = some (.word x) ∧
      x.eval ρ = 0) ∧ s.code = .word (.lit (Trap.code k)) ∧ s.code ≠ .word (.lit 0) := by
  obtain ⟨x,n,read,code,h⟩ := ok.result
  obtain ⟨zero,eq,_⟩ := TLS.sentinel (h 0)
  change n = Trap.code k at eq
  rw [code,eq]
  exact ⟨⟨x,read,zero⟩,rfl,by intro bad; cases bad⟩

def stopped : Node File → Prop
  | .stop _ => True
  | .run _ => False

theorem branch_runs (x : Transfer) (ρ : Inputs) : ¬stopped (x.move.pick ρ) := by
  cases x with
  | go => exact id
  | test => rw [Transfer.move,branch_pick]; split <;> exact id

theorem is_return {op : Mnemonic} (h : isReturn op = true) : op = .ret := by
  cases op <;> first | rfl | contradiction

theorem return_only (ok : issue e a s = some mv) (h : mv.pick ρ = .stop ans) :
    (∃ l ∈ e.lines, l.pc = s.pc ∧ l.inst.operation.name = .ret) ∧ Exit s a ρ (ans.eval ρ) := by
  obtain ⟨l,mem,pc,step⟩ := fetched ok
  unfold execute at step
  split at step
  · next ret =>
    obtain ⟨_,read,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    cases h
    exact ⟨⟨l,mem,pc,is_return (Bool.and_eq_true_iff.mp ret).1⟩,observed read ρ⟩
  · obtain ⟨t,_,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    exact False.elim (branch_runs t ρ (h ▸ trivial))

theorem edge_of_member {ls : List Line} {pc xs} (h : Stream.Partition pc xs ls) :
    ∀ u ∈ ls, u.inst.edge u.pc = some u.edge := by
  induction h with
  | nil => simp
  | cons _ e _ ih =>
    intro u mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact e
    · exact ih _ tail

theorem installed (file : read elf name = some e) (ok : issue e a s = some mv)
    {mem : ByteMap} (loaded : mem.Executable e.elf.entry.value e.elf.body.toList) :
    ∃ i edge, mem.fetch s.pc = some i ∧ i.Resolved s.pc edge ∧ s.pc+i.length < 2^64 ∧
      i.edge s.pc = some edge ∧ ⟨s.pc,i,edge⟩ ∈ e.lines ∧
      execute e a s ⟨s.pc,i,edge⟩ = some mv := by
  obtain ⟨l,member,pc,step⟩ := fetched ok
  have part := (decoded file).2.2.1
  rw [← pc]
  exact ⟨_,_,part.fetch loaded member,(part.member member).2.2.2,(part.member member).2.2.1,
    edge_of_member part _ member,member,step⟩

end Oath.X64.LLVM.Target
