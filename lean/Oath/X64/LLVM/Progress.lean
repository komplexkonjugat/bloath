import Oath.X64.LLVM.Observe

/- A schedule is an arbitrary function on dynamic production indices.
   The environment chooses it, independently for each call. There is no
   schedule in a certificate. Only arithmetic reads the schedule, through
   choose; every permitted result has a preimage (all_replies).

   This is a whole-call simulation for a closed, effect-free fragment.
   The source segment can be taken once the schedule is known. Subsequent
   target steps stutter with strictly decreasing rank. The rank is ghost
   data: even a zero rank does not disable a target edge. -/
namespace Oath.X64.LLVM
open Oath.BIR.Generic
open Oath.Ground (Path Link must Eventually)
set_option backward.match.sparseCases false

def sourceTree (m : V31.Module) (a : ABI) :=
  explore (Source.issue m.image.code m.entry) m.image.code.length
    (.run ⟨Source.seed a.inputs,0⟩)

namespace GroundProgress
open Oath.X64.LLVM.Target (File Image)

abbrev Words := Nat → Nat

inductive Point where
  | enter
  | live (tape : Words) (rank : Nat) (node : Node File)

def start (e : Image) (a : ABI) (stale : Bool) :=
  Node.run (Target.initial a e.elf.entry.value stale)

inductive Edge (e : Image) (a : ABI) (w : Words) (stale : Bool) : Point → Point → Prop where
  | schedule (tape : Words) :
    Edge e a w stale .enter (.live tape (Target.budget e) (start e a stale))
  | execute {s mv tape k} (hit : Target.issue e a s = some mv) :
    Edge e a w stale (.live tape k (.run s)) (.live tape (k-1) (mv.pick ⟨w,tape⟩))

def rank (e : Image) : Point → Nat
  | .enter => Target.budget e + 1
  | .live _ n _ => n

def out (w : Words) : Point → Outcome → Prop
  | .live tape _ (.stop ans),o => ans.eval ⟨w,tape⟩ = o
  | _,_ => False

def initial (m : V31.Module) (a : ABI) (mode : BIR.Mode) (w : Words) :=
  Source.start m.entry ⟨w,fun _ => 0⟩ (Source.seed a.inputs) mode

-- Only arguments occur in the initial source store.
theorem fresh (m a mode w tape) :
    initial m a mode w = Source.start m.entry ⟨w,tape⟩ (Source.seed a.inputs) mode := by
  rw [initial,← seeded _ [] _ _ _,← seeded _ [] _ _ _]
  rfl

def rel (m : V31.Module) (e : Image) (a : ABI) (mode : BIR.Mode) (w : Words)
    (stale : Bool) : Point → Config → Prop
  | .enter,i => i = initial m a mode w ∧
      ∃ t, sourceTree m a = some t ∧ Target.tree e a stale = some t
  | .live tape k node,i =>
      ∃ t, explore (Target.issue e a) k node = some t ∧ Source.sees mode i (t.eval ⟨w,tape⟩)

def link (m : V31.Module) (e : Image) (a : ABI) (mode : BIR.Mode) (w : Words) (stale : Bool) :
    Link (Edge e a w stale) (Wide m.image.code) where
  rel := rel m e a mode w stale
  rank := fun x _ => rank e x
  next := by
    intro x y i h edge
    cases edge with
    | schedule tape =>
      obtain ⟨rfl,t,src,dst⟩ := h
      have seed : Source.denotes m.entry ⟨w,tape⟩ mode (.run ⟨Source.seed a.inputs,0⟩)
          (initial m a mode w) := fresh ..
      obtain ⟨n,j,path,seen⟩ := Source.runs src seed
      exact ⟨n,j,path,⟨t,dst,seen⟩,fun _ => Nat.lt_succ_self _⟩
    | @execute s mv tape k hit =>
      obtain ⟨t,ok,seen⟩ := h
      cases k with
      | zero => contradiction
      | succ k =>
        obtain ⟨_,u,next,steps,eq⟩ := explored ok ⟨w,tape⟩
        cases Option.some.inj (next.symm.trans hit)
        exact ⟨0,i,.nil,⟨u,steps,eq.symm ▸ seen⟩,fun _ => Nat.lt_succ_self k⟩

variable {m : V31.Module} {a : ABI} {e : Image} {mode : BIR.Mode} {w : Words} {stale : Bool}

theorem reflects (src : sourceTree m a = some t) (dst : Target.tree e a stale = some t)
    (path : Path (Edge e a w stale) .enter n y) (stop : out w y o) (mode : BIR.Mode) :
    ∃ k j, Path (Wide m.image.code) (initial m a mode w) k j ∧ Source.sees mode j o := by
  have root : (link m e a mode w stale).rel .enter (initial m a mode w) := ⟨rfl,t,src,dst⟩
  refine Ground.reflect (link m e a mode w stale) (out w) (Source.sees mode) ?_ root path stop
  intro x i v h finished
  cases x with
  | enter => contradiction
  | live tape k node =>
    cases node with
    | run => contradiction
    | stop ans =>
      obtain ⟨u,hit,seen⟩ := h
      rw [explore] at hit
      cases hit
      change ans.eval ⟨w,tape⟩ = v at finished
      exact ⟨0,i,.nil,finished ▸ seen⟩

def safe (e : Image) (a : ABI) (stale : Bool) : Point → Prop
  | .enter => ∃ t, Target.tree e a stale = some t
  | .live _ k node => ∃ t, explore (Target.issue e a) k node = some t

theorem progress (w : Words) (x : Point) (h : safe e a stale x) :
    (∃ o, out w x o) ∨ must (Edge e a w stale) x (fun y => safe e a stale y ∧ rank e y < rank e x) := by
  cases x with
  | enter =>
    refine .inr ⟨⟨_,.schedule (fun _ => 0)⟩,?_⟩
    intro y step
    cases step
    exact ⟨h,Nat.lt_succ_self _⟩
  | live tape k node =>
    cases node with
    | stop => exact .inl ⟨_,rfl⟩
    | run s =>
      obtain ⟨t,ok⟩ := h
      cases k with
      | zero => contradiction
      | succ k =>
        obtain ⟨mv,u,hit,steps,_⟩ := explored ok ⟨w,tape⟩
        refine .inr ⟨⟨_,.execute hit⟩,?_⟩
        intro y step
        cases step with
        | execute same =>
          cases Option.some.inj (same.symm.trans hit)
          exact ⟨⟨u,steps⟩,Nat.lt_succ_self _⟩

theorem total (dst : Target.tree e a stale = some t) (w : Words) :
    Eventually (must (Edge e a w stale)) (fun y => safe e a stale y ∧ ∃ o, out w y o) .enter :=
  (Ground.block (safe e a stale) _ (rank e) (progress w) .enter ⟨t,dst⟩).1

theorem returns (path : Path (Edge e a w stale) .enter n y) (stop : out w y o) :
    ∃ tape s l, l ∈ e.lines ∧ l.pc = s.pc ∧ l.inst.operation.name = .ret ∧
      Target.Exit s a ⟨w,tape⟩ o := by
  cases path with
  | nil => contradiction
  | more _ edge =>
    cases edge with
    | schedule => contradiction
    | @execute s mv tape k hit =>
      cases h : mv.pick ⟨w,tape⟩ with
      | run => rw [h] at stop; contradiction
      | stop ans =>
        rw [h] at stop
        obtain ⟨⟨l,mem,pc,ret⟩,ex⟩ := Target.return_only hit h
        change ans.eval ⟨w,tape⟩ = o at stop
        exact ⟨tape,s,l,mem,pc,ret,stop ▸ ex⟩

theorem agree (src : sourceTree m a = some t) (dst : Target.tree e a stale = some t)
    (path : Path (Edge e a w stale) .enter n y) (stop : out w y o) (mode : BIR.Mode) (name : Octets) :
    ∃ tape s, Target.Exit s a ⟨w,tape⟩ o ∧
      ∃ k j, Path (Wide m.image.code)
        ((entry m.entry name a).start (args ⟨w,tape⟩ a.inputs) mode) k j ∧ Source.sees mode j o := by
  obtain ⟨tape,s,_,_,_,_,ex⟩ := returns path stop
  refine ⟨tape,s,ex,?_⟩
  rw [seeded,← fresh]
  exact reflects src dst path stop mode

end GroundProgress
end Oath.X64.LLVM
