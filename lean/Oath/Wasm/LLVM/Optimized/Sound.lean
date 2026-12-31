import Oath.Wasm.LLVM.Optimized.Validate
import Oath.Wasm.LLVM.Optimized.Walk

/- The consumer chooses the exports, original links, allowed edits,
   writable reservations and trap identities. Reconstruct the proposed
   bodies from the candidate. Both semantic procedures start at the
   decoded ABI and validate the original checked semantics. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (Config Wide)
open BIR.Opt.Release (Arg)
open Ground (Path Eventually must)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Subject where
  target : Target
  release : Ground.GroundGate.Pair
  policy : Option Policy := none

def Subject.cyclic (u : Subject) := u.policy.any Policy.cyclic
def Subject.area (u : Subject) := (u.policy.getD {}).area

def Subject.Direct (u : Subject) (old new : Bytes) (a : ABI) (m : BIR.Generic.V31.Module) :=
  let p := specOf u.target a m
  match u.policy with
  | none => Corresponds old a p ∧ Corresponds new a p
  | some policy => Symbolic p policy old a ∧ Symbolic p policy new a

def Subject.Valid (u : Subject) (old new : Bytes) (a : ABI) (m : BIR.Generic.V31.Module) :=
  if u.cyclic then
    let p := specOf u.target a m
    Loops.Corresponds old a.entry p u.area ∧ Loops.Corresponds new a.entry p u.area
  else u.Direct old new a m

def Subject.compare (u : Subject) (old new : Bytes) (a : ABI) (m : BIR.Generic.V31.Module) :
    Check (u.Valid old new a m) :=
  if loop : u.cyclic then do
    guard (a.result = .i32 ∧ (u.policy.getD {}).owner = a.id)
    let p := specOf u.target a m
    let b ← Loops.compare old u.target a.entry p u.area
    let c ← Loops.compare new u.target a.entry p u.area
    return ⟨by rw [Valid,ite_eq_left loop]; exact ⟨b.down,c.down⟩⟩
  else match h : u.policy with
  | none => do
    let b ← registersOnly u.target old a m
    let c ← registersOnly u.target new a m
    return ⟨by rw [Valid,ite_eq_right loop,Direct,h]; exact ⟨b.down,c.down⟩⟩
  | some policy => do
    let b ← validate (specOf u.target a m) policy old a u.target
    let c ← validate (specOf u.target a m) policy new a u.target
    return ⟨by rw [Valid,ite_eq_right loop,Direct,h]; exact ⟨b.down,c.down⟩⟩

def Subject.Bound (u : Subject) (old new : Bytes) :=
  let r := u.release
  ∃ (m n : BIR.Generic.V31.Module) (a : ABI),
    BIR.Generic.V31.decodeModule r.original = some m ∧
    BIR.Generic.V31.decodeModule r.candidate = some n ∧
    ABI.bind m u.target.symbol = some a ∧ ABI.bind n u.target.symbol = some a ∧
    BIR.Generic.Batch.Exact m.image r.requests r.original r.candidate ∧
    n.image = BIR.Generic.Batch.candidate m.image r.requests ∧
    (∀ k ∈ BIR.Generic.Batch.sites r.requests, k.definition = a.id) ∧
    u.Valid old new a m ∧ u.Valid old new a n

def Subject.prove (u : Subject) (old new : Bytes) : Check (u.Bound old new) := do
  let r := u.release
  match pre : BIR.Generic.V31.decodeModule r.original,post : BIR.Generic.V31.decodeModule r.candidate with
  | some m,some n =>
    match entry : ABI.bind m u.target.symbol with
    | none => none
    | some a =>
      if ok : ABI.bind n u.target.symbol = some a ∧
          BIR.Generic.Batch.validate r.requests r.original r.candidate ∧
          (BIR.Generic.Batch.sites r.requests).all (fun k => decide (k.definition = a.id)) then
        let b ← u.compare old new a m
        let c ← u.compare old new a n
        return ⟨by
          obtain ⟨exact,image⟩ := batch_exact (r := r) pre post ok.2.1
          exact ⟨m,n,a,pre,post,entry,ok.1,exact,image,
            fun _ mem => of_decide_eq_true (List.all_eq_true.mp ok.2.2 _ mem),b.down,c.down⟩⟩
      else none
  | _,_ => none

structure Job where
  baseline : Bytes
  units : List Subject

def Job.targets (j : Job) := j.units.map Subject.target

-- The register path rejects vector loops, tails and widened loads. The
-- memory path checks each access against its own policy, including the
-- v128 stores that clear a leaf frame.
def supported (ops : List Instr) :=
  !(ops.any fun op => op matches .simd ..) || ops.all fun
    | .simd _ arg => registerArg arg
    | op => linear op

def Job.check (j : Job) (wasm : Bytes) (h : Sidecar) :=
  decide (hints j.targets wasm = some h) && !j.units.isEmpty &&
    ((j.units.zip h).all (fun (u,r) => u.policy.isSome || supported r.2.body.ops) &&
      decide ((j.targets.map Target.symbol).Pairwise (· ≠ ·))) &&
    isolate j.targets j.baseline wasm && j.units.all (fun u => (u.prove j.baseline wasm).isSome)

theorem Job.bound {j : Job} {wasm : Bytes} {h : Sidecar} (ok : j.check wasm h) :
    hints j.targets wasm = some h ∧ j.units ≠ [] ∧ Isolated j.targets j.baseline wasm ∧
    ∀ u ∈ j.units, u.Bound j.baseline wasm := by
  simp only [check,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨hint,units⟩,_⟩,stable⟩,proof⟩ := ok
  exact ⟨of_decide_eq_true hint,by intro eq; rw [eq] at units; contradiction,isolated stable,
    fun u mem => checked (x := u.prove j.baseline wasm) (List.all_eq_true.mp proof u mem)⟩

theorem Job.refuse {j : Job} {wasm : Bytes} {u : Subject} (mem : u ∈ j.units)
    (bad : (u.prove j.baseline wasm).isSome = false) (h : Sidecar) : j.check wasm h = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 u mem
  exact Bool.false_ne_true (bad.symm.trans hit)

theorem terminal {goal : State → Prop} (run : Eventually (must Step) goal s)
    (final : ∀ t, goal t → t.stopped) (path : Path Step s n t) (done : t.stopped) : goal t := by
  induction run generalizing n with
  | done _ ok =>
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,_⟩
    · exact ok
    · exact False.elim (GroundProgress.stopped (final _ ok) edge)
  | step _ _ h _ ih =>
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,rest⟩
    · obtain ⟨_,edge⟩ := h.1
      exact False.elim (GroundProgress.stopped done edge)
    · exact ih _ (h.2 _ edge) rest

def Completion (u : Subject) (p : Spec) (mode : BIR.Mode) (s v : State) (i : Config) : Prop :=
  match u.policy with
  | none => ∃ fuel n y, Path Trace.step ⟨fuel,{},s⟩ n y ∧ y.state = v ∧ p.matches mode y i
  | some policy => Matches p policy s.store v i

theorem caller {p w initial v i} (ok : Matches p w initial v i) {vs}
    (ret : v.control = .returned vs) (j : Nat) (outside : j < w.stack.low ∨ w.stack.top ≤ j) :
    v.store.memory.bind (·.read j) = initial.memory.bind (·.read j) := by
  obtain ⟨_,_,_,_,_,old,mem,exit⟩ := ok
  rcases exit with ⟨_,_,_,_,_,_,_,_,_,patch⟩|⟨_,_,_,_,_,_,_,_,bad,_⟩
  · rw [old,mem]; apply patch.outside
    rcases outside with lo|hi
    · exact .inl lo
    · by_cases le : w.stack.low ≤ w.stack.top
      · right; rw [Window.size,Nat.add_sub_of_le le]; exact hi
      · rw [Window.size,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le),Nat.add_zero]
        exact Nat.lt_or_ge ..
  · rw [ret] at bad; contradiction

theorem terminates {goal : State → Prop} (run : Eventually (must Step) goal s)
    (final : ∀ t, goal t → t.stopped) : Eventually (must Step) (fun t => t.stopped) s := by
  induction run with
  | done _ h => exact .done _ (final _ h)
  | step _ _ h _ ih => exact .step _ _ h ih

namespace Job
variable {j : Job} {wasm : Bytes} {h : Sidecar} {u : Subject} {m : BIR.Generic.V31.Module}
  {a : ABI} {args : List Arg} {s : State}
  (ok : j.check wasm h) (selected : u ∈ j.units)
  (src : BIR.Generic.V31.decodeModule u.release.original = some m)
  (entry : ABI.bind m u.target.symbol = some a)
include ok selected src entry

variable (cycle : u.cyclic) (valid : a.entry.valid .web args)
    {mem} (shape : Loops.Geometry wasm mem) (mapped : Loops.Mapped mem args)
    (invoke : Loops.invoke wasm a.entry args mem = some s)
section
include cycle valid shape mapped invoke
theorem loopSimulation (mode : BIR.Mode) :
    ∃ link : Loops.Simulation m.image.code (Loops.Goal (specOf u.target a m)
      mode mem s.store.globals u.area), link.cut s (a.entry.start args mode) := by
  obtain ⟨_,_,_,pre,_,sym,_,_,_,_,proof,_⟩ := (bound ok).2.2.2 u selected
  cases Option.some.inj (src.symm.trans pre)
  cases Option.some.inj (entry.symm.trans sym)
  rw [Subject.Valid,ite_eq_left cycle] at proof
  obtain ⟨_,link,launch,_,cut⟩ := proof.2.2 args valid mem shape mapped mode
  cases Option.some.inj (invoke.symm.trans launch)
  exact ⟨link,cut⟩

theorem loopExecution {v n} (steps : Path Step s n v) (done : v.stopped) (mode : BIR.Mode) :
    ∃ k i, Path (Wide m.image.code) (a.entry.start args mode) k i ∧
      Loops.Goal (specOf u.target a m) mode mem s.store.globals u.area v i := by
  obtain ⟨link,cut⟩ := loopSimulation ok selected src entry cycle valid shape mapped invoke mode
  exact link.execution cut steps done

theorem loopProgress {v n} (steps : Path Step s n v) (live : v.stopped = false) :
    ∃ t, Step v t := by
  obtain ⟨link,cut⟩ := loopSimulation ok selected src entry cycle valid shape mapped invoke .contract
  obtain ⟨_,_,_,r,_⟩ := Ground.track link.link (link.next cut) steps
  rcases r with ⟨bad,_⟩|⟨_,_,_,seg,_⟩
  · rw [live] at bad; contradiction
  · cases seg with
    | last eq | more eq _ _ => exact ⟨_,_,eq,.tick⟩

end

variable (direct : u.cyclic = false) (call : a.invoke wasm args = some s)
include direct call

theorem validated : u.Direct j.baseline wasm a m ∧ a.entry.valid .web args ∧
    start wasm a.symbol (registers a.inputs args) = some s := by
  obtain ⟨_,_,_,pre,_,sym,_,_,_,_,proof,_⟩ := (bound ok).2.2.2 u selected
  cases Option.some.inj (src.symm.trans pre)
  cases Option.some.inj (entry.symm.trans sym)
  rw [Subject.Valid,direct,ite_eq_right Bool.false_ne_true] at proof
  exact ⟨proof,ABI.invoked.mp call⟩

theorem execution {v n} (steps : Path Step s n v) (done : v.stopped) (mode : BIR.Mode) :
    ∃ k i, Path (Wide m.image.code) (a.entry.start args mode) k i ∧
      Completion u (specOf u.target a m) mode s v i := by
  obtain ⟨proof,valid,beginCall⟩ := validated ok selected src entry direct call
  unfold Subject.Direct at proof
  unfold Completion
  cases e : u.policy <;> rw [e] at proof
  · obtain ⟨fuel,y,k,i,trace,eq,path,post⟩ := proof.2.agree (mode := mode) valid beginCall steps done
    exact ⟨k,i,path,fuel,n,y,trace,eq,post⟩
  · obtain ⟨_,k,i,t,beginNew,path,run,final⟩ := proof.2 args valid mode
    cases Option.some.inj (beginNew.symm.trans beginCall)
    have same := terminal run.total (by rintro _ rfl; exact run.path.2) steps done
    exact ⟨k,i,path,same.symm ▸ final⟩

theorem progress : Eventually (must Step) (fun t => t.stopped) s := by
  obtain ⟨proof,valid,beginCall⟩ := validated ok selected src entry direct call
  unfold Subject.Direct at proof
  cases e : u.policy <;> rw [e] at proof
  · obtain ⟨_,_,start,_,cover⟩ := proof.2 args valid .frozen
    cases Option.some.inj (beginCall.symm.trans start)
    suffices ∀ {p i x}, GroundProgress.Cover p i x → Eventually (must Step) (fun t => t.stopped) x.state
      from this cover
    intro p i x h
    induction h with
    | stop done => exact .done _ done
    | step _ _ enabled _ ih => exact .step _ _ ⟨enabled,fun _ e => e⟩ ih
  · obtain ⟨_,_,_,_,beginNew,_,run,_⟩ := proof.2 args valid .frozen
    cases Option.some.inj (beginNew.symm.trans beginCall)
    exact terminates run.total (by rintro _ rfl; exact run.path.2)

end Job
end Oath.Wasm.LLVM.Optimized
