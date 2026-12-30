import Oath.X64.LLVM.Calls.Control

/- A checked instruction covers every successor, including an independent
   choice of quiet NaN in every producing lane. No reply, dynamic rank,
   symbolic state or branch choice is an input to the architectural Step. -/
namespace Oath.X64.LLVM.Calls
open Arch
open Loops (Same withArgs Safe Window ProbeAction)
open Oath.X64.LLVM.Target (Image)
open Replay (Host)
set_option backward.match.sparseCases false

def fetchAt (e : Image) (pc : Nat) : Option (Decoded × Event) := do
  let i ← parse (← window e pc)
  return (i,← event e pc i)

def fetched (e : Image) (m : Machine) : Option (Decoded × Event) := do
  let i ← parse (m.core.mem.window m.core.pc 15)
  return (i,← event e m.core.pc i)

def Step (e : Image) (h : Host) (s t : Run) :=
  s.state.done = false ∧ ∃ i ev, fetched e s.state.cpu = some (i,ev) ∧
    ∃ z, Raw s.state.cpu z ∧ finish e h s z ev = some t

def ProbeEdge (top : Nat) (e : Image) (s t : Run) (p z : Int) :=
  ∃ i ev x y, fetched e s.state.cpu = some (i,ev) ∧ Window (-4096) p x y i.calls ∧
    s.state.cpu.core.regs.read GP.rsp = some (ptr top x) ∧
    (t.state.done = false → t.state.cpu.core.regs.read GP.rsp = some (ptr top y)) ∧
    ProbeAction top {s.state.cpu.core with pc := s.state.cpu.core.pc+i.length}
      t.state.cpu.core.mem p x i.op i.operands z y

def ProbedStep (top : Nat) (e : Image) (h : Host) (s t : Run × Int) :=
  Step e h s.1 t.1 ∧ ProbeEdge top e s.1 t.1 s.2 t.2

def Enabled (e : Image) (h : Host) (s : Run) :=
  (∃ t, Step e h s t) ∧ ∃ i ev, fetched e s.state.cpu = some (i,ev) ∧
    ∀ z, Raw s.state.cpu z → ∃ t, finish e h s z ev = some t

def advanceAll (e : Image) (a : ABI) (f : Frame) : Option (List (Node Frame)) := do
  let (i,ev) ← fetchAt e f.pc
  guard (f.pc+i.length < 2^64)
  let u ← turn e a (f.atPC (f.pc+i.length)) i ev
  Option.guard (fun us => us.all fun n =>
    decide (Window (-4096) f.mark f.sp (after f n).sp i.calls)) u.val

variable {b : World} {h : Host} {a : ABI} {s : Run} {f : Frame}

theorem fetched_ok (loaded : Loaded b) (v : Valid b j q m)
    (ok : fetchAt b.image q.file.pc = some (i,ev)) :
    fetched b.image m = some (i,ev) ∧ issueCPU m = i.exec m := by
  simp only [fetchAt,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨xs,get,_,op,_,edge,rfl,rfl⟩ := ok
  simp only [fetched,issueCPU,ite_eq_left v.rel.mx,v.rel.pc,loaded.window_eq v.safe get,op,edge,
    bind,Option.bind,pure]
  exact ⟨trivial,trivial⟩

theorem finish_pc (pc : Nat) (e h s z ev) :
    finish e h (Run.atPC s pc) z ev = finish e h s z ev := by cases ev <;> rfl

theorem advance_ok (host : BoundHost b h) (loaded : Loaded b) (v : Live b f s)
    (ok : advanceAll b.image a f = some us) :
    Enabled b.image h s ∧ ∀ t, Step b.image h s t → ∃ u ∈ us, ∃ σ,
      Same f.bank.fresh b.arg σ ∧ f.bank.fresh ≤ (after f u).bank.fresh ∧
      Post (withArgs b σ) h a f t u ∧ ProbeEdge b.sp b.image s t f.mark (after f u).mark := by
  obtain ⟨⟨i,ev⟩,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at rest
  split at rest <;> try contradiction
  rename_i small
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl,win⟩ := Option.guard_eq_some_iff.mp eq
  obtain ⟨hit,op⟩ := fetched_ok loaded v.valid get
  let pc := f.pc+i.length
  have next : Live b (f.atPC pc) (s.atPC pc) :=
    ⟨v.active,v.serial,v.valid.atPC pc,v.spine⟩
  obtain ⟨p,act,all⟩ := u.property rfl loaded host next
  have issue : issueCPU s.state.cpu = .ok p := by
    rw [op,i.exec_ok _ (by rw [v.valid.rel.pc]; exact small),v.valid.rel.pc]
    exact act
  have produces : ∀ z, Raw s.state.cpu z → p.Next z := by
    rintro z ⟨_,eq,run⟩
    cases issue.symm.trans eq
    exact run
  constructor
  · obtain ⟨t,reply,_⟩ := all _ (Plan.usual_next p)
    rw [finish_pc] at reply
    refine ⟨⟨t,v.active,i,ev,hit,_,⟨p,issue,Plan.usual_next p⟩,reply⟩,i,ev,hit,fun z run => ?_⟩
    obtain ⟨y,did,_⟩ := all z (produces z run)
    exact ⟨y,(finish_pc pc _ _ _ _ _).symm.trans did⟩
  rintro t ⟨_,i',ev',same,z,run,did⟩
  cases hit.symm.trans same
  obtain ⟨y,reply,n,mem,σ,old,le,post,probe⟩ := all z (produces z run)
  rw [finish_pc] at reply
  cases Option.some.inj (reply.symm.trans did)
  have bound := of_decide_eq_true (List.all_eq_true.mp win _ mem)
  refine ⟨n,mem,σ,old,?_,?_,i,ev,f.sp,(after f n).sp,hit,bound,v.valid.rel.sp,?_,?_⟩
  · cases n <;> exact le
  · cases n <;> exact post
  · intro active
    cases n with
    | run => exact post.valid.rel.sp
    | stop => exact False.elim (Bool.false_ne_true (active.symm.trans post.1))
  · rw [v.valid.rel.pc]
    cases n <;> exact probe

end Oath.X64.LLVM.Calls
