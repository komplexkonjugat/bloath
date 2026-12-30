import Oath.X64.LLVM.Step

/- Entry requirements describe bytes, permissions, registers and loader
   bindings only. In particular there is no success premise on any run,
   post-state, symbolic file or floating-point schedule. -/
namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Bank intArg vecArg)
open Structural.Numeric (Input inputs Channel)
open GroundProgress (Words)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {a : ABI}

def World.tape (b : World) (u : Words) := {b with arg := {b.arg with reply := u}}
def World.stale (b : World) := decide (b.wire ≠ 0)

structure Installed (b : World) (h : Host) (a : ABI) : Prop where
  layout : Layout b
  host : BoundHost b h
  pc : b.start.core.pc = b.image.elf.entry.value
  defined : ∀ i, ∃ v, b.start.core.regs.value i = some v
  args : inputs b.start a.inputs (a.inputs.map fun p => (argument p).eval b.arg) = true
  text : b.start.core.mem.Executable b.image.elf.entry.value b.image.elf.body.toList
  got : ∀ p, b.image.service p "_setjmp" = true → b.start.core.mem.load p 8 = some b.setjmp
  writable : ∀ i w, File.allocated i w → Width w → RW b.start.core.mem (b.addr i) (w/8)
  parent : b.start.core.mem.load (b.tls+0x488) 8 = some b.parent ∧ b.parent < 2^64
  active : b.start.core.mem.load (b.tls+0x434) 1 = some 0
  code : b.start.core.mem.load (b.tls+0x430) 4 = some b.wire
  depth : b.start.core.mem.load (b.tls+0x5c8) 4 = some b.depth
  upper : b.start.core.mem.load (b.tls+0x5cc) 4 = some b.upper
  message : ∃ v, b.start.core.mem.load (b.tls+0x30) 1 = some v ∧ v < 256 ∧ (b.wire = 0 → v = 0)

theorem Installed.tape (init : Installed b h a) (u : Words) : Installed (b.tape u) h a := by
  refine ⟨?_,init.host,init.pc,init.defined,init.args,init.text,init.got,init.writable,
    init.parent,init.active,init.code,init.depth,init.upper,init.message⟩
  have geo := init.layout
  exact ⟨geo.ready,geo.stack,geo.ret,geo.tls,geo.wire,geo.low,geo.high,geo.placed,
    geo.separate,geo.outside,geo.got,geo.call,geo.buffer⟩

theorem Installed.memory (init : Installed b h a) :
    Memory b (Target.reserved b.stale) b.start.core.mem := by
  refine ⟨init.text,init.layout.ret,init.got,init.writable,?_⟩
  intro cell mem
  simp only [Target.reserved,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
    dsimp only <;> rw [init.layout.placed _ (by decide) (by decide)]
  · refine ⟨by decide,b.wire,init.code,?_,Nat.lt_of_le_of_lt init.layout.wire (by decide)⟩
    by_cases zero : b.wire = 0
    · rw [World.stale,ite_eq_right (fun h => (show b.wire ≠ 0 from of_decide_eq_true h) zero)]
      exact zero
    · rw [World.stale,ite_eq_left (decide_eq_true zero)]
      exact ⟨rfl,zero⟩
  · exact ⟨by decide,0,init.active,rfl,by decide⟩
  · exact ⟨by decide,b.parent,init.parent.1,rfl,init.parent.2⟩
  · exact ⟨by decide,b.depth,init.depth,rfl,init.layout.low⟩
  · exact ⟨by decide,b.upper,init.upper,rfl,init.layout.high⟩
  · obtain ⟨v,read,small,clear⟩ := init.message
    refine ⟨by decide,v,read,?_,small⟩
    by_cases zero : b.wire = 0
    · rw [World.stale,ite_eq_right (fun h => (show b.wire ≠ 0 from of_decide_eq_true h) zero)]
      exact clear zero
    · rw [World.stale,ite_eq_left (decide_eq_true zero)]
      trivial

theorem assign (b : World) (ps : List Input) (g v : Bank)
    (args : inputs b.start ps (ps.map fun p => (argument p).eval b.arg) = true)
    (gp : BankOK b g b.start.core.regs)
    (vec : ∀ i : GP, Holds b (b.start.vec i).low.val (v i.val)) :
    BankOK b (ps.foldl intArg g) b.start.core.regs ∧
      ∀ i : GP, Holds b (b.start.vec i).low.val (ps.foldl vecArg v i.val) := by
  induction ps generalizing g v with
  | nil => exact ⟨gp,vec⟩
  | cons p ps ih =>
    obtain ⟨param,tail⟩ := Bool.and_eq_true_iff.mp args
    apply ih _ _ tail
    · intro i
      obtain ⟨x,read,den⟩ := gp i
      refine ⟨x,read,?_⟩
      cases chan : p.channel <;> rw [intArg,chan] <;> try exact den
      rename_i j
      dsimp only
      split
      · next eq =>
        cases (Fin.ext (Nat.eq_of_beq_eq_true eq) : i = j)
        rw [chan,Channel.read,full read] at param
        exact Nat.eq_of_beq_eq_true param
      · exact den
    · intro i
      cases chan : p.channel <;> rw [vecArg,chan] <;> try exact vec i
      rename_i fmt j
      dsimp only
      split
      · next eq =>
        cases (Fin.ext (Nat.eq_of_beq_eq_true eq) : i = j)
        rw [chan,Channel.read] at param
        exact Nat.eq_of_beq_eq_true param
      · exact vec i

theorem Installed.initial (init : Installed b h a) :
    Related b (Target.initial a b.image.elf.entry.value b.stale) {cpu := b.start} := by
  have base : BankOK b (fun n => if Target.keep n then .saved n else .unknown)
      b.start.core.regs := by
    intro i
    obtain ⟨x,hx⟩ := init.defined i
    refine ⟨_,hx,?_⟩
    dsimp only
    split
    · exact ⟨i,rfl,full hx⟩
    · trivial
  obtain ⟨gp,vec⟩ := assign b a.inputs _ (fun _ => .unknown) init.args base (fun _ => trivial)
  refine ⟨rfl,init.layout,init.pc,?_,vec,unknown _ _,init.layout.align.2,init.memory,?_,rfl⟩
  · intro i
    obtain ⟨x,read,den⟩ := gp i
    refine ⟨x,read,?_⟩
    rw [File.gp]
    split
    · next eq =>
      have same : i = GP.rsp := Fin.ext (Nat.eq_of_beq_eq_true eq)
      subst i
      change x.toNat = ptr b.sp 0
      rw [ptr_zero _ (Nat.lt_of_le_of_lt (Nat.le_add_right ..) init.layout.align.1)]
      exact Option.some.inj ((full read).symm.trans init.layout.stack)
    · exact den
  · intro q e; contradiction

end Oath.X64.LLVM.Arch
