import Oath.X64.Replay.Domain

/- The existing structural invariant is a prefix condition on all
   processor replies. Use it with the decreasing row rank, never a
   successful bounded invocation or a proposed return value. -/
namespace Oath.X64.Replay
open Oath.BIR.Generic (Config Wide Policy Visits)
open Oath.Ground (Eventually must Path)
open Structural
set_option backward.match.sparseCases false

variable {bound id : Nat}

private theorem storage_live {ctx : Storage.Context}
    (h : Storage.Related ctx bound m i)
    (ends : Eventually (must (Wide ctx.image.program.code)) Stopped i) :
    Eventually (must ctx.image.Step) (fun u => u.core.pc = ctx.image.stop) m := by
  refine drain (widen (Storage.link ctx bound) (fun e => .canonical e)) _ ?_ h ends
  rintro _ _ ⟨c,safe,rfl,_⟩
  rcases (safe 0 _ .nil).2 with ⟨_,exit⟩|⟨_,next⟩
  · obtain ⟨eq,r⟩ := Structural.finished exit
    exact .inl (eq ▸ r.pc)
  exact .inr (Storage.transition next).1.1

private theorem heap_live {ctx : Heap.Context}
    (runtime : Heap.Contract ctx.rt provider) (h : Heap.Related ctx bound m i)
    (ends : Eventually (must (Wide ctx.image.program.code)) Stopped i) :
    Eventually (must (ctx.Step provider)) (fun u => u.machine.core.pc = ctx.image.stop) m := by
  refine drain (widen (Heap.link runtime bound) (fun e => .canonical e)) _ ?_ h ends
  rintro _ _ ⟨c,safe,rfl,_⟩
  rcases (safe 0 _ .nil).2 with ⟨_,exit⟩|⟨_,next⟩
  · obtain ⟨_,_,eq,r⟩ := Heap.finished exit
    exact .inl (eq ▸ r.pc)
  have tr := Heap.transition next
  exact .inr (Heap.step runtime tr.running tr.move).1

-- A floating instruction can have many valid raw results. Project the
-- termination proof to *every* processor successor, preserving the
-- particular payload selected by that successor.
private def monitored (ctx : Numeric.Context) (bound : Nat) :
    Ground.Link (Numeric.Edge ctx bound) (Wide ctx.plan.program.code) where
  rel c i := Numeric.Safe ctx bound c ∧ c.source = i
  rank c _ := c.left
  next := by
    intro c d i h e
    obtain ⟨_,_,path,eq,drop⟩ := (Numeric.link ctx bound).next h.2 e
    exact ⟨_,_,path,⟨h.1.after e,eq⟩,drop⟩

private theorem numeric_live {ctx : Numeric.Context} {c : Numeric.Cursor}
    (h : Numeric.Safe ctx bound c)
    (ends : Eventually (must (Wide ctx.plan.program.code)) Stopped c.source) :
    Eventually (must (Numeric.Run ctx)) (fun u => u.core.pc = ctx.image.stop) c.machine := by
  have ready (d : Numeric.Cursor) (i : Config) (r : (monitored ctx bound).rel d i) :
      d.machine.core.pc = ctx.image.stop ∨ ∃ u, Numeric.Edge ctx bound d u := by
    by_cases stop : d.machine.core.pc = ctx.image.stop
    · exact .inl stop
    obtain ⟨u,e⟩ := (Numeric.enabled r.1 stop).1
    obtain ⟨_,_,_,edge,_⟩ := Numeric.control r.1 ⟨stop,e⟩
    exact .inr ⟨_,edge⟩
  have run := drain (monitored ctx bound) (fun d => d.machine.core.pc = ctx.image.stop)
    ready (t := c) ⟨h,rfl⟩ ends
  clear ends
  induction run with
  | done _ endp => exact .done _ endp
  | step d _ move _ ih =>
    obtain ⟨⟨u,edge⟩,all⟩ := move
    refine .step _ (Numeric.Run ctx d.machine)
      ⟨⟨u.machine,(Numeric.transition edge).live,edge.1⟩,fun _ e => e⟩ ?_
    intro m next
    obtain ⟨v,_,rfl,e,_,safe⟩ := Numeric.control h next
    exact ih v (all v e) safe

def report (p : DSO.Plan) (t : Numeric.Binary) (call : DSO.Call) (m out : Machine) (o : Outcome) :=
  ∃ r, r.out = out ∧ r.answer = o ∧ DSO.Observation p t call m r

def Body (a : Model) (x : Words) (p : DSO.Plan) (t : Numeric.Binary)
    (call : DSO.Call) (m : Machine) : Prop :=
  match p with
  | .storage q => ∀ e, Storage.prepare DSO.bodyPC q t.toText (call.storage m) = some e →
    Storage.Safe ⟨q,e,call.args⟩ call.bound (Storage.start q (call.storage m) call.bound) →
    Invocation a x e.Step m (fun u => u.core.pc = e.stop) (report p t call m)
  | .heap q => ∀ ctx, Heap.prepare DSO.bodyPC q t.toText (call.heap m) = some ctx →
    ∀ provider, Heap.Contract ctx.rt provider →
    Heap.Safe ctx call.bound (Heap.start q (call.heap m) call.bound) →
    Invocation a x (ctx.Step provider) (Heap.clean m) (fun u => u.machine.core.pc = ctx.image.stop)
      (fun u => report p t call m u.machine)
  | .numeric q => ∀ ctx, Numeric.prepare DSO.bodyPC q t (call.numeric m) = some ctx →
    Numeric.Safe ctx call.bound (Numeric.start q (call.numeric m) call.bound) →
    Invocation a x (Numeric.Run ctx) m (fun u => u.core.pc = ctx.image.stop) (report p t call m)

def Shared (a : Model) (id : Nat) (ws : List Nat) (p : DSO.Plan) (t : Numeric.Binary) :=
  Covers p.entry id ws ∧ ∀ x (call : DSO.Call) m, DSO.Entered call.thread call.caller m →
    call.args = actual x ws 0 → p.inputs call = true → Body a x p t call m

private theorem word_list (args : List BIR.Opt.Release.Arg)
    (h : args.all (· matches .word _) = true) :
    (args.flatMap Storage.raw).map BIR.Opt.Release.Arg.word = args := by
  induction args with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp h
    cases head with
    | view => contradiction
    | word => exact congrArg (List.cons _) (ih rest)

theorem shared {d : BIR.Generic.V31.Module} {p : DSO.Plan}
    (c : DSO.Correspondence d elf p t) (same : p.program.code = d.image.code)
    (domain : Covers p.entry id ws)
    (runs : ∀ x, ReleaseRun a x d.image.code (start id ws x)) : Shared a id ws p t := by
  refine ⟨domain,?_⟩
  intro x call m entered abi inputs
  obtain ⟨valid,args⟩ := domain x
  rw [← abi] at valid args
  have run := runs x
  rw [← same,← args] at run
  have finish {out} (ret : DSO.Returns p t call m out) :
      ∃ o, report p t call m out o ∧ Answers a x o := by
    obtain ⟨r,eq,obs⟩ := c.paths call m out valid inputs entered ret
    obtain ⟨_,i,_,_,_,_,visit,exit⟩ := obs.observed
    exact ⟨r.answer,⟨r,eq,rfl,obs⟩,run.reflects _ ⟨i,visit.lift Policy.wide,exit.source⟩⟩
  cases p with
  | storage q =>
    intro e prep safe
    refine ⟨fun _ _ path stop => finish ⟨e,_,prep,safe,path,stop⟩,fun h => ?_⟩
    exact storage_live (ctx := ⟨q,e,call.args⟩) ⟨Storage.start q (call.storage m) call.bound,safe,rfl,rfl⟩
      (by rw [(Storage.prepared prep).1]; exact run.live h)
  | heap q =>
    intro ctx prep provider runtime safe
    refine ⟨fun _ _ path stop => finish ⟨ctx,provider,_,_,prep,runtime,safe,path,rfl,stop⟩,fun h => ?_⟩
    exact heap_live runtime ⟨Heap.start q (call.heap m) call.bound,safe,rfl,rfl⟩
      (by rw [(Storage.prepared (Heap.prepared prep).1).1]; exact run.live h)
  | numeric q =>
    intro ctx prep safe
    refine ⟨fun _ _ path stop => finish ⟨ctx,_,prep,safe,path,stop⟩,fun h => ?_⟩
    apply numeric_live safe
    obtain ⟨_,_,both⟩ := (Option.any_eq_true ..).mp inputs
    change Eventually _ _ (q.exportFn.start ((call.args.flatMap Storage.raw).map .word) .frozen)
    rw [(Numeric.prepared prep).plan,word_list _ (Bool.and_eq_true_iff.mp both).1]
    exact run.live h

end Oath.X64.Replay
