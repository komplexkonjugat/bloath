import Oath.Wasm.LLVM.Loops.Launch

/- The consumer fixes the release links, all allowed check promotions,
   the physical trap identity and the writable array interval. Check the
   candidate against the original semantics even if its BIR has proved
   bounds. Keep unselected code and all other sections byte-exact. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Generic (Wide Config)
open BIR.Opt.Release (Arg)
open Ground (Path)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Subject where
  target : Target
  release : Ground.GroundGate.Pair
  area : Area := clean

def Subject.spec (u : Subject) (m : BIR.Generic.V31.Module) : Spec :=
  ⟨m.image.code,m.entry,u.target.physical,u.target.base,.i32⟩

def Subject.Bound (u : Subject) (old new : Bytes) :=
  let r := u.release
  ∃ (m n : BIR.Generic.V31.Module) (e : Exported),
    BIR.Generic.V31.decodeModule r.original = some m ∧
    BIR.Generic.V31.decodeModule r.candidate = some n ∧
    bindExport m u.target.symbol = some e ∧ bindExport n u.target.symbol = some e ∧
    BIR.Generic.Batch.Exact m.image r.requests r.original r.candidate ∧
    n.image = BIR.Generic.Batch.candidate m.image r.requests ∧
    (∀ site ∈ BIR.Generic.Batch.sites r.requests, site.definition = e.id) ∧
    Corresponds old e (u.spec m) u.area ∧ Corresponds new e (u.spec m) u.area ∧
    Corresponds new e (u.spec n) u.area

def Subject.prove (u : Subject) (old new : Bytes) : Check (u.Bound old new) := do
  let r := u.release
  match pre : BIR.Generic.V31.decodeModule r.original,post : BIR.Generic.V31.decodeModule r.candidate with
  | some m,some n =>
    match left : bindExport m u.target.symbol with
    | none => none
    | some e =>
      if h : bindExport n u.target.symbol = some e ∧
          BIR.Generic.Batch.validate r.requests r.original r.candidate ∧
          (BIR.Generic.Batch.sites r.requests).all (fun site => decide (site.definition = e.id)) then
        let b ← compare old u.target e (u.spec m) u.area
        let c ← compare new u.target e (u.spec m) u.area
        let d ← compare new u.target e (u.spec n) u.area
        return ⟨by
          obtain ⟨exact,image⟩ := batch_exact (r := r) pre post h.2.1
          exact ⟨m,n,e,pre,post,left,h.1,exact,image,
            fun _ mem => of_decide_eq_true (List.all_eq_true.mp h.2.2 _ mem),b.down,c.down,d.down⟩⟩
      else none
  | _,_ => none

structure Job where
  baseline : Bytes
  units : List Subject

def Job.targets (j : Job) := j.units.map Subject.target

def Job.accept (j : Job) (wasm : Bytes) :=
  !j.units.isEmpty && decide ((j.targets.map Target.symbol).Pairwise (· ≠ ·)) &&
    isolate j.targets j.baseline wasm && j.units.all (fun u => (u.prove j.baseline wasm).isSome)

def Job.check (j : Job) (wasm : Bytes) (h : Sidecar) :=
  decide (hints j.targets wasm = some h) && j.accept wasm

theorem Job.sound {j : Job} {wasm} (ok : j.accept wasm) :
    j.units ≠ [] ∧ Isolated j.targets j.baseline wasm ∧
    ∀ u ∈ j.units, u.Bound j.baseline wasm := by
  obtain ⟨p,units⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,stable⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨nonempty,_⟩ := Bool.and_eq_true_iff.mp p
  exact ⟨by intro eq; rw [eq] at nonempty; contradiction,isolated stable,
    fun u mem => checked (x := u.prove j.baseline wasm) (List.all_eq_true.mp units u mem)⟩

theorem Job.bound {j : Job} {wasm h} (ok : j.check wasm h) :
    hints j.targets wasm = some h ∧ Isolated j.targets j.baseline wasm ∧
    ∀ u ∈ j.units, u.Bound j.baseline wasm := by
  obtain ⟨same,valid⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true same,(sound valid).2⟩

theorem Job.no_hint {j : Job} {wasm} {u : Subject} (mem : u ∈ j.units)
    (bad : ¬u.Bound j.baseline wasm) (h : Sidecar) : j.check wasm h = false :=
  Bool.eq_false_iff.mpr fun ok => bad ((bound ok).2.2 u mem)

theorem Job.refuse {j : Job} {wasm} {u : Subject} (mem : u ∈ j.units)
    (bad : (u.prove j.baseline wasm).isSome = false) (h : Sidecar) : j.check wasm h = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2 u mem
  exact Bool.false_ne_true (bad.symm.trans yes)

namespace Job
variable {j : Job} {wasm : Bytes} {h : Sidecar} {u : Subject} {m : BIR.Generic.V31.Module}
  {e : Exported} {args : List Arg} {mem : Memory} {s : State}
  (ok : j.check wasm h) (selected : u ∈ j.units)
  (src : BIR.Generic.V31.decodeModule u.release.original = some m)
  (entry : bindExport m u.target.symbol = some e) (valid : e.valid .web args)
  (shape : Geometry wasm mem) (mapped : Mapped mem args)
  (call : invoke wasm e args mem = some s)
include ok selected src entry valid shape mapped call

theorem simulation (mode : BIR.Mode) :
    ∃ link : Simulation m.image.code (Goal (u.spec m) mode mem s.store.globals u.area),
      link.cut s (e.start args mode) := by
  obtain ⟨_,_,_,pre,_,sym,_,_,_,_,_,proof,_⟩ := (bound ok).2.2 u selected
  cases Option.some.inj (src.symm.trans pre)
  cases Option.some.inj (entry.symm.trans sym)
  obtain ⟨_,link,launch,_,cut⟩ := proof.2 args valid mem shape mapped mode
  cases Option.some.inj (call.symm.trans launch)
  exact ⟨link,cut⟩

theorem execution {v n} (steps : Path Step s n v) (done : v.stopped) (mode : BIR.Mode) :
    ∃ k i, Path (Wide m.image.code) (e.start args mode) k i ∧
      Goal (u.spec m) mode mem s.store.globals u.area v i := by
  obtain ⟨link,cut⟩ := simulation ok selected src entry valid shape mapped call mode
  exact link.execution cut steps done

theorem progress {v n} (steps : Path Step s n v) (live : v.stopped = false) : ∃ t, Step v t := by
  obtain ⟨link,cut⟩ := simulation ok selected src entry valid shape mapped call .contract
  obtain ⟨_,_,_,r,_⟩ := Ground.track link.link (link.next cut) steps
  rcases r with ⟨bad,_⟩|⟨_,_,_,seg,_⟩
  · rw [live] at bad; contradiction
  · cases seg with
    | last eq | more eq _ _ => exact ⟨_,_,eq,.tick⟩

theorem divergence {run : Nat → State} (start : run 0 = s)
    (steps : ∀ i, Step (run i) (run (i+1))) (mode : BIR.Mode) :
    ∃ source : Nat → Config, source 0 = e.start args mode ∧
      ∀ i, Wide m.image.code (source i) (source (i+1)) := by
  obtain ⟨link,cut⟩ := simulation ok selected src entry valid shape mapped call mode
  exact link.divergence (start.symm ▸ cut) steps

end Job

theorem caller {spec mode mem globals area t i} (out : Goal spec mode mem globals area t i)
    {vs} (ret : t.control = .returned vs) :
    t.store.globals = globals ∧ t.store.poisoned = false ∧
    ∃ m, t.store.memory = some m ∧ ∀ j, j < area.base ∨ area.base+area.size ≤ j →
      m.read j = mem.read j := by
  obtain ⟨_,_,m,_,_,memory,exit⟩ := out
  rcases exit with ⟨_,_,_,_,ok,same,patch⟩|⟨_,_,_,_,_,_,bad,_⟩
  · exact ⟨same,ok,m,memory,patch.outside⟩
  · rw [ret] at bad; contradiction

theorem poisoned {spec mode mem globals area t i} (out : Goal spec mode mem globals area t i)
    {why} (trap : t.control = .trapped why) :
    t.store.poisoned = true ∧ (∀ u, ¬Step t u) ∧
      ∀ key xs initial, t.store.invoke key xs initial = none ∧ t.reuse key xs = none := by
  obtain ⟨_,_,_,_,_,_,exit⟩ := out
  rcases exit with ⟨_,_,_,bad,_⟩|⟨_,_,_,_,_,bad,_⟩
  · rw [trap] at bad; contradiction
  · refine ⟨bad,fun _ => poisoned_terminal bad,fun key xs init => ⟨poison_blocks bad key xs init,?_⟩⟩
    rw [State.reuse,trap]

end Oath.Wasm.LLVM.Loops
