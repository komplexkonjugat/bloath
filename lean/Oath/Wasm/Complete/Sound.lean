import Oath.Wasm.Complete.Derivation

/- The consumer supplies source obligations for every allowed call, in
   both modes. A proved tag cannot discharge one. Register traces need
   no termination premise: the trace derivation covers every Wide reply.
   The same binary handles ordinary calls, denials and raw ABI failures. -/
namespace Oath.Wasm.Structural.Complete
open BIR.Generic (Execution Reachable Code)
open BIR.Opt.Release (Arg Domain)
open Ground (Eventually must Path)
set_option backward.match.sparseCases false

structure Authorized (p : Bundle) : Prop where
  functions : ∀ e ∈ p.entries, ∀ mem ns args, Wrappers.Input p.cfg e mem ns args →
    ∀ mode, ∃ v, Execution p.cfg.p.code (e.start args mode) v ∧ Wrappers.Supported v
  services : ∀ a ∈ p.leaves, a.kind = .heap → ∀ mem ns, Input p a mem ns →
    ∀ mode, ∃ v o, Execution a.p.code (a.start ns mode) v ∧ observes v o

structure ExecutionAt (code : Code) (p : Bundle) (d : Parts) (bs : Bytes) (mode : BIR.Mode) : Prop where
  functions : ∀ e ∈ p.entries, ∀ mem ns args, Wrappers.Input p.cfg e mem ns args →
    ∃ t s v w, startWith bs e.symbol mem ns = some t ∧
      Execution code (e.start args mode) v ∧ Reachable code (e.start args mode) (.stop s v,w) ∧
      Eventually (must Step) (fun u =>
        Wrappers.Aligned p.cfg p.table (p.module d) e.id mem u (.stop s v,w) ∧
        ∃ after, u.store.memory = some after ∧
          ∀ i, 16 ≤ i → i < p.cfg.space.floor → after.read i = mem.read i) t
  services : ∀ a ∈ p.leaves, a.kind = .heap → ∀ mem ns, Input p a mem ns →
    ∀ host, Heap.Contract host →
      ∃ t v o, startWith bs a.entry.symbol mem ns = some t ∧
        Execution code (a.start ns mode) v ∧ observes v o ∧
        let ok := fun u => targetOut u o ∧ ∃ j, Reachable code (a.start ns mode) j ∧
          sourceOut j o ∧ Services.Final a.p mem u j
        Eventually (must (Heap.Step host)) (fun u => Heap.Denied host t u ∨ ok u) t ∧
        (Heap.Funded host t → Eventually (must (Heap.Step host)) ok t)
  registers : ∀ a ∈ p.leaves, a.kind = .registers → ∀ mem ns, Input p a mem ns →
    ∃ t, startWith bs a.entry.symbol mem ns = some t ∧
      let i := a.start ns mode
      Eventually (must Step) (Float.Matches code i) t ∧
      (∀ x, Float.Returns code i x ↔ ∃ u, Float.Reaches t u ∧ targetOut u (.returned x)) ∧
      ∀ n u, Path Step t n u → (∀ v, ¬Step u v) → Float.Matches code i u

variable {p : Bundle} {d : Parts} {src bs : Bytes} {s : Selection} {m : BIR.Generic.V31.Module}

theorem execution (bound : Bound s m p) (h : Supported p d) (auth : Authorized p)
    (mode : BIR.Mode) : ExecutionAt m.image.code p d (p.file d).encode mode := by
  constructor
  · intro e member mem ns args input
    obtain ⟨v,run,out⟩ := auth.functions e member mem ns args input mode
    obtain ⟨x,w,visit⟩ := run.finish .start
    obtain ⟨t,start,all⟩ := cfg_execution h member input run out
    rw [← bound.code]
    exact ⟨t,x,v,w,start,run,visit,all _ _ visit⟩
  · intro a member kind mem ns input host contract
    obtain ⟨v,o,run,out⟩ := auth.services a member kind mem ns input mode
    obtain ⟨t,start,result⟩ := heap_execution h member kind input contract run out
    rw [← (bound.leaf member).2.2]
    exact ⟨t,v,o,start,run,out,result⟩
  · intro a member kind mem ns input
    rw [← (bound.leaf member).2.2]
    exact register_exact h member kind input mode

-- A rejected domain point still executes. The frozen trap identifies
-- the root and records the origin that the contract exit omits.
theorem exclusion {domain : Domain} {allow : BIR.Generic.Policy} {e : Wrappers.EntrySpec}
    {mem : Memory} {ns : List Nat} {args : List Arg}
    (h : Supported p d) (member : e ∈ p.entries) (inputs : Wrappers.Input p.cfg e mem ns args)
    (web : domain.arch = .web) (reject : domain.denies p.entries p.cfg.p.code allow)
    (outside : domain.inside e args = false) :
    Execution p.cfg.p.code (e.start args .contract) .denied ∧
    ∃ o t, Execution p.cfg.p.code (e.start args .frozen) (.trap 4 o) ∧
      startWith (p.file d).encode e.symbol mem ns = some t ∧
      Eventually (must Step) (fun u => Wrappers.Sealed u (record e.id o 4) ∧
        ∃ after, u.store.memory = some after ∧ after.record 0 = some [5,o.getD 0xffffffff,e.id,0]) t := by
  obtain ⟨o,both⟩ := reject e member args (web.symm ▸ inputs.valid) outside
  have run : Execution p.cfg.p.code (e.start args .frozen) (.trap 4 o) := (both .frozen).run
  obtain ⟨x,w,visit⟩ := run.finish .start
  obtain ⟨t,start,all⟩ := cfg_execution h member inputs run ⟨nofun,fun _ => nofun⟩
  refine ⟨(both .contract).run,o,t,run,start,?_⟩
  have total := all x w visit
  clear start all
  induction total with
  | done _ hit =>
    cases hit.1 with
    | trap root fail =>
      have sealed : Wrappers.Sealed _ (record e.id o 4) := root rfl rfl ▸ fail.1
      exact .done _ ⟨sealed,sealed.exact.2.2.2.1⟩
  | step _ _ move _ ih => exact .step _ _ move ih

theorem correspondence (ok : accept src s bs) :
    ∃ m p d, BIR.Generic.V31.decodeModule src = some m ∧ Bound s m p ∧ Supported p d ∧
      bs = (p.file d).encode ∧ validate bs = some (p.module d) ∧
      (Authorized p → ∀ mode, ExecutionAt m.image.code p d bs mode) := by
  obtain ⟨m,p,d,dec,_,bound,h,rfl⟩ := compiled (binding.mp ok)
  exact ⟨m,p,d,dec,bound,h,rfl,(completeness h).2.2.2.1,execution bound h⟩

theorem guaranteed (fragment : FragmentOf src s p d) (auth : Authorized p) :
    ∃ m bs, BIR.Generic.V31.decodeModule src = some m ∧ Bound s m p ∧
      compile src s = some bs ∧ bs = (p.file d).encode ∧
      parse bs = some (p.module d) ∧ decode bs = some (p.module d) ∧
      validate bs = some (p.module d) ∧ accept src s bs ∧
      ExecutionAt m.image.code p d bs .contract ∧ ExecutionAt m.image.code p d bs .frozen := by
  obtain ⟨read,h⟩ := fragment.read
  obtain ⟨m,decode,select⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,build,rfl,parsed,back,valid,checked⟩ := automatic fragment
  have bound := Selection.bound select
  have run := execution bound h auth
  exact ⟨m,_,decode,bound,build,rfl,parsed,back,valid,checked,run _,run _⟩

theorem refuse_change (ok : compile src s = some bs) {changed : Bytes} (diff : changed ≠ bs) :
    accept src s changed = false := by
  exact Bool.eq_false_iff.mpr fun checked => diff (Option.some.inj ((binding.mp checked).symm.trans ok))

end Oath.Wasm.Structural.Complete
