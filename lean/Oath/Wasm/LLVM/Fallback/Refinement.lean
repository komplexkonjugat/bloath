import Oath.Wasm.LLVM.Fallback.Validate

/- Retain the consumer's choice of baseline, ABI and memory policy.
   The LLVM paths start at the checked release link. The structural
   paths start at the batch candidate, with preservation on authorized
   roots and the usual obligations for source execution and services. -/
namespace Oath.Wasm.LLVM.Fallback
open Ground
open GroundGate (Key Route)
open BIR.Generic (Wide Reachable)
open BIR.Generic.V31 (decodeModule)
open Structural
set_option backward.match.sparseCases false

def Scalar (u : UnitSpec) (bs : Bytes) :=
  ∃ m a, decodeModule u.release.original = some m ∧ ABI.bind m u.target.symbol = some a ∧
    ∀ args t, a.invoke bs args = some t → ∀ n v, Path Step t n v → v.stopped → ∀ mode,
      ∃ fuel y k i, Path LLVM.Trace.step ⟨fuel,{},t⟩ n y ∧ y.state = v ∧
        Path (Wide m.image.code) (a.entry.start args mode) k i ∧
        (specOf u.target a m).matches mode y i

def Cyclic (e : Loops.Exported) (p : Spec) (area : Loops.Area) (bs : Bytes) :=
  ∀ args mem t, e.valid .web args → Loops.Geometry bs mem → Loops.Mapped mem args →
    Loops.invoke bs e args mem = some t →
    ∀ n v, Path Step t n v → v.stopped → ∀ mode,
      ∃ k i, Path (Wide p.code) (e.start args mode) k i ∧ Loops.Goal p mode mem t.store.globals area v i

def Loop (u : Loops.Subject) (bs : Bytes) :=
  ∃ m e, decodeModule u.release.original = some m ∧ Loops.bindExport m u.target.symbol = some e ∧
    Cyclic e (u.spec m) u.area bs

def Extended (u : Optimized.Subject) (bs : Bytes) :=
  ∃ m a, decodeModule u.release.original = some m ∧ ABI.bind m u.target.symbol = some a ∧
    (u.cyclic → Cyclic a.entry (specOf u.target a m) u.area bs) ∧
    (u.cyclic = false → ∀ args t, a.invoke bs args = some t →
      ∀ n v, Path Step t n v → v.stopped → ∀ mode,
        ∃ k i, Path (Wide m.image.code) (a.entry.start args mode) k i ∧
          Optimized.Completion u (specOf u.target a m) mode t v i)

def Baseline.Paths (a : Baseline) (s : Subject) (bs : Bytes) :=
  let t := a.target s
  let r := s.leaf.release
  Isolated [t] a.bytes bs ∧
    match a.permission with
    | .clean => Scalar ⟨t,r⟩ bs ∨ Loop ⟨t,r,Loops.clean⟩ bs ∨ Extended ⟨t,r,none⟩ bs
    | .area area => Loop ⟨t,r,area⟩ bs
    | .memory p => Extended ⟨t,r,some p⟩ bs

theorem scalar {u : UnitSpec} (ok : (Job.mk old [u]).check bs h) :
    Isolated [u.target] old bs ∧ Scalar u bs := by
  obtain ⟨_,stable,checked⟩ := Job.bound ok
  obtain ⟨m,_,a,src,_,entry,_⟩ := checked u (.head _)
  exact ⟨stable,m,a,src,entry,fun _ _ call _ _ path done =>
    Job.execution ok (.head _) src entry call path done⟩

theorem loops {u : Loops.Subject} (ok : (Loops.Job.mk old [u]).check bs h) :
    Isolated [u.target] old bs ∧ Loop u bs := by
  obtain ⟨_,stable,checked⟩ := Loops.Job.bound ok
  obtain ⟨m,_,e,src,_,entry,_⟩ := checked u (.head _)
  exact ⟨stable,m,e,src,entry,fun _ _ _ valid shape mapped call _ _ path done =>
    Loops.Job.execution ok (.head _) src entry valid shape mapped call path done⟩

theorem extended {u : Optimized.Subject} (ok : (Optimized.Job.mk old [u]).check bs h) :
    Isolated [u.target] old bs ∧ Extended u bs := by
  obtain ⟨_,_,stable,checked⟩ := Optimized.Job.bound ok
  obtain ⟨m,_,a,src,_,entry,_⟩ := checked u (.head _)
  exact ⟨stable,m,a,src,entry,fun cycle _ _ _ valid shape mapped call _ _ path done =>
    Optimized.Job.loopExecution ok (.head _) src entry cycle valid shape mapped call path done,
    fun direct _ _ call _ _ path done =>
      Optimized.Job.execution ok (.head _) src entry direct call path done⟩

theorem Baseline.paths {a : Baseline} (ok : a.validate s bs h) : a.Paths s bs := by
  unfold Baseline.validate at ok
  unfold Paths
  cases eq : a.permission <;> rw [eq] at ok
  · simp only [Bool.or_eq_true] at ok
    rcases ok with (hit|hit)|hit
    · exact ⟨(Fallback.scalar hit).1,.inl (Fallback.scalar hit).2⟩
    · exact ⟨(Fallback.loops hit).1,.inr (.inl (Fallback.loops hit).2)⟩
    · exact ⟨(extended hit).1,.inr (.inr (extended hit).2)⟩
  · exact Fallback.loops ok
  · exact extended ok

-- A closed path cannot pass an unresolved service call. If it reaches
-- a return or trap, it agrees with the open execution up to that point.
theorem services {goal : State → Prop} (run : Eventually (must (Heap.Step host)) goal t)
    (final : ∀ a, goal a → ∀ b, ¬Step a b)
    (path : Path Step t n v) (done : v.stopped) : goal v := by
  induction run generalizing n with
  | done _ out =>
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,_⟩
    · exact out
    · exact False.elim (final _ out _ edge)
  | step x _ live _ ih =>
    obtain ⟨y,openStep⟩ := live.1
    rcases Ground.first path with ⟨_,rfl⟩|⟨u,_,⟨p,hit,next⟩,rest⟩
    · unfold Heap.Step Heap.next at openStep
      cases eq : x.control <;> simp [State.stopped,eq,issue,dispatch,Heap.resume] at done openStep
    · have eq : u = y := by
        rw [Heap.Step,Heap.next,hit] at openStep
        cases next <;> cases openStep
        rfl
      cases eq
      exact ih _ (live.2 _ openStep) rest

structure Paths (code : BIR.Generic.Code) (p : Complete.Bundle) (d : Complete.Parts)
    (bs : Bytes) (mode : BIR.Mode) : Prop extends Complete.ExecutionAt code p d bs mode where
  cfg : ∀ e ∈ p.entries, ∀ mem ns args, Wrappers.Input p.cfg e mem ns args →
    ∃ t s v w, Complete.startWith bs e.symbol mem ns = some t ∧
      Reachable code (e.start args mode) (.stop s v,w) ∧
      ∀ n u, Path Step t n u → u.stopped →
        Wrappers.Aligned p.cfg p.table (p.module d) e.id mem u (.stop s v,w)
  heap : ∀ a ∈ p.leaves, a.kind = .heap → ∀ mem ns, Complete.Input p a mem ns →
    ∀ host, Heap.Contract host →
      ∃ t o, Complete.startWith bs a.entry.symbol mem ns = some t ∧
        ∀ n u, Path Step t n u → u.stopped → Heap.Denied host t u ∨
          targetOut u o ∧ ∃ j, Reachable code (a.start ns mode) j ∧
            sourceOut j o ∧ Complete.Services.Final a.p mem u j

theorem paths (run : Complete.ExecutionAt code p d bs mode) : Paths code p d bs mode := by
  refine ⟨run,?_,?_⟩
  · intro e member mem ns args input
    obtain ⟨t,s,v,w,call,_,src,all⟩ := run.functions e member mem ns args input
    refine ⟨t,s,v,w,call,src,fun _ _ path done =>
      (Float.terminal_goal all ?_ path (fun _ => GroundProgress.stopped done)).1⟩
    rintro u ⟨h,_⟩ z
    cases h with
    | word _ _ _ out => exact target_final out
    | denial _ _ bad | trap _ bad => exact bad.1.exact.2.2.2.2.2 z
  · intro a member kind mem ns input host contract
    obtain ⟨t,_,o,call,_,_,all,_⟩ := run.services a member kind mem ns input host contract
    refine ⟨t,o,call,fun _ _ path done => services all ?_ path done⟩
    rintro u (denied|⟨out,_⟩) _
    · exact poisoned_terminal (Heap.exhausted_terminal denied.1).1
    · exact target_final out

def StructuralPaths (s : Subject) (bs : Bytes) (method : Method) :=
  match selection s method with
  | some sel => ∃ p d, Complete.Bound sel s.image p ∧ Complete.Supported p d ∧
      bs = (p.file d).encode ∧ Wasm.validate bs = some (p.module d) ∧
      (Complete.Authorized p → ∀ mode, Paths s.image.image.code p d bs mode)
  | none => Complete.Fold.Refines s.image s.symbol bs

def Refines (base : Lookup) (k : Key) (r : Route) (bs : Bytes) :=
  ∃ s, resolve k = some s ∧ Bound k s ∧ Preserves s ∧
    match r with
    | .llvm => ∃ a, base k = some a ∧ a.Paths s bs
    | .structural => ∃ m, compile s m = some bs ∧ accept s m bs ∧ StructuralPaths s bs m

theorem fast_sound {base : Lookup} (k bs h) (ok : fast base k bs h = true) :
    Refines base k .llvm bs := by
  obtain ⟨s,read,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨a,found,rest⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨_,_,pass⟩ := (Option.any_eq_true ..).mp rest
  exact ⟨s,read,resolved read,(resolved read).preserved,a,found,
    Baseline.paths (Bool.and_eq_true_iff.mp pass).2⟩

theorem structural_sound {base : Lookup} (k bs m) (ok : structural k bs m = true) :
    Refines base k .structural bs := by
  obtain ⟨s,read,pass⟩ := (Option.any_eq_true ..).mp ok
  refine ⟨s,read,resolved read,(resolved read).preserved,m,binding.mp pass,pass,?_⟩
  unfold StructuralPaths
  unfold accept at pass
  cases eq : selection s m <;> rw [eq] at pass
  · exact Complete.Fold.correspondence pass
  · obtain ⟨_,p,d,src,bound,layout,bytes,valid,run⟩ := Complete.correspondence pass
    cases Option.some.inj (src.symm.trans (resolved read).decoded)
    exact ⟨p,d,bound,layout,bytes,valid,fun auth mode => paths (run auth mode)⟩

theorem publication {base : Lookup} (ok : (build source base k offer).output = some (r,bs)) :
    source k = true ∧ Refines base k r bs ∧
      (GroundFallback.due (driver source base) k offer = true → r = .structural ∧
        ∃ m, emit k = some (bs,m) ∧ structural k bs m = true) :=
  GroundFallback.publication (G := Refines base) (d := driver source base)
    fast_sound structural_sound ok

end Oath.Wasm.LLVM.Fallback
