import Oath.Wasm.Linear.Transfer

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Saved)
open Oath.BIR.Generic (Datum Config World Instruction Reachable)
set_option backward.match.sparseCases false

variable {g : Image} {m : Module} {before : Memory} {i j : Config}
  {l : Layout} {c : Site} {h : Point} {ls : Locals} {fs : List Frame}
  {r : Ram} {saved : List (Saved Datum)} {f : BIR.Frame Datum} {row : Instruction}
  {rest : List Instr} {w : World} {s : BIR.Generic.State} {fuel : Nat} {cmd : Cmd}

theorem command_step (ok : staticOK g m) (a : Active g m l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls f.get)
    (stack : Suspended g m {r with sp := r.sp+(g.plan l).size} saved fs)
    (keep : Untouched g.space before r.mem) (frozen : w.mode = .frozen)
    (hit : BIR.Generic.fetch g.p.code ⟨l.id,f.block,f.pc⟩ = some row)
    (ready : cmd.readyAt l c row.origin rest h)
    (cont : cmd.continues → walk g l h c f.block fuel (f.pc+1) rest)
    (effect : Performs g l c r ls ⟨l.id,f,saved⟩ w row.origin cmd j) :
    Advances g m before (r.run c ls fs (cmd.code l row.origin ++ rest) []) j := by
  have room := Nat.le_trans win.space (Nat.le_trans (Nat.le_add_right ..) win.high)
  induction effect with
  | next flow patch updated =>
    obtain ⟨both,post⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨checks,mid⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨after,_,go⟩ := flow.run env checks mid
    rw [Cmd.code,List.append_assoc]
    refine ⟨_,go (.last (issuing (after.typed (xs := []) mid) (after.typed (xs := []) post) rfl rfl)),
      .inr ⟨_,_,_,rfl,.atRow a after (win.patch patch) updated
        (stack.preserve patch win.low (Nat.le_refl _)) (cont rfl) rfl (fun seg => seg),rfl,?_⟩⟩
    intro i hi
    exact (patch.outside _ (.inl (Nat.lt_of_lt_of_le hi win.low))).trans (keep i hi)
  | jump flow updated pc mem =>
    simp only [Cmd.readyAt,Bool.and_eq_true_iff,decide_eq_true_eq] at ready
    obtain ⟨⟨⟨checks,mid⟩,target⟩,post⟩ := ready
    obtain ⟨after,_,go⟩ := flow.run env checks mid
    have next := after.move a.head.1 (a.head.2.trans a.same.symm)
    rw [Cmd.code,List.append_assoc]
    exact ⟨_,go (.last (issuing (after.typed (xs := []) mid) (next.typed (xs := []) post) rfl
      (restart target))),.inr ⟨_,_,_,rfl,to_block a after win updated stack mem pc rfl
        (fun seg => seg),rfl,keep⟩⟩
  | call args small mem index len charge dest =>
    exact call_transfer ok a env win live stack keep ready (cont rfl) args small mem index len charge dest
  | ret flow small =>
    obtain ⟨checks,post⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨after,_,go⟩ := flow.run env checks post
    obtain ⟨u,path,done⟩ := return_step (f := f) (w := w) (o := row.origin) a after stack small keep post
    rw [Cmd.code,List.append_assoc]
    exact ⟨u,go path,done⟩
  | @fail k =>
    obtain ⟨u,path,trap,mem,eq,p⟩ := trap_exact (e := record l.id row.origin k) (rest := rest) env room ready
    rw [Change.next,frozen]
    exact ⟨u,path,.inl (.trap hit trap eq keep p)⟩
  | pass test _ ih =>
    simp only [Cmd.readyAt,Bool.and_eq_true_iff] at ready
    obtain ⟨⟨⟨checks,mid⟩,cond⟩,valid⟩ := ready
    obtain ⟨_,_,go⟩ := test.run env checks mid
    obtain ⟨u,path,done⟩ := ih valid cont
    simp only [Cmd.code,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨u,go (pass env mid (Bool.and_eq_true_iff.mp cond).2 path),done⟩
  | @stop test k q flow =>
    simp only [Cmd.readyAt,Bool.and_eq_true_iff] at ready
    obtain ⟨⟨⟨checks,mid⟩,cond⟩,_⟩ := ready
    obtain ⟨_,_,go⟩ := flow.run env checks mid
    obtain ⟨p,inside,good⟩ := any_some (Bool.and_eq_true_iff.mp cond).1
    obtain ⟨ops,valid⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨enter,fn,modEq,_⟩ := branch (n := 1) rfl inside env mid
    obtain ⟨u,path,trap,mem,eq,patch⟩ := trap_exact (env.move fn modEq) room valid
    simp only [Cmd.code,List.append_assoc,List.cons_append,List.nil_append,Change.next,frozen]
    refine ⟨u,go (enter ?_),.inl (.trap hit trap eq keep patch)⟩
    unfold Ram.atPoint
    rw [of_decide_eq_true ops]; exact path

theorem advance {t : State} (ok : staticOK g m) (safe : Safe g.p.code i) (frozen : i.2.mode = .frozen)
    (visit : Reachable g.p.code i (.run s,w)) (atRow : Running g m t s)
    {mem : Memory} (memory : t.store.memory = some mem) (keep : Untouched g.space before mem) :
    ∃ j u, edge g.p.code (.run s,w) j ∧ Segment t u ∧ Matches g m before u j := by
  cases atRow with
  | @atRow l h c r ls fs frame saved rest fuel _ a env win live stack ready eq lead =>
    cases Option.some.inj (memory.symm.trans eq)
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨row,hit,after⟩ := any_some ready
      obtain ⟨cmd,low,body⟩ := any_some after
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true] at body
      obtain ⟨⟨⟨dest,code⟩,valid⟩,cont⟩ := body
      have atSite : Row g l c r ls ⟨l.id,frame,saved⟩ w row :=
        ⟨hit,safe.defined visit hit,dest,win.toWindow,live,a.link.arity,a.link.locals⟩
      obtain ⟨j,step,effect⟩ := row_effect atSite low
      obtain ⟨u,path,done⟩ := command_step (fuel := fuel) ok a env win live stack keep
        ((mode_fixed visit).trans frozen) hit valid (fun more => cont.resolve_left (by simp [more])) effect
      refine ⟨j,u,step,lead ?_,done⟩
      conv => lhs; arg 5; rw [code]
      exact path

def boundaries (before : Memory) (ok : staticOK g m) (safe : Safe g.p.code i)
    (frozen : i.2.mode = .frozen) : Boundaries g.p.code where
  cut t j := Reachable g.p.code i j ∧ Matches g m before t j
  advance := by
    rintro t j ⟨visit,done | ⟨s,w,mem,rfl,live,eq,keep⟩⟩
    · exact .inl done.out
    · obtain ⟨j,u,step,seg,after⟩ := advance ok safe frozen visit live eq keep
      exact .inr ⟨j,u,step,seg,.step visit step,after⟩

-- Strengthen the observable result with the original caller bytes,
-- restored stack on return, and all four handler words on a trap.
theorem transfer {t : State} (ok : staticOK g m) (safe : Safe g.p.code i)
    (frozen : i.2.mode = .frozen) (start : Matches g m before t i) {o : Answer}
    (run : Ground.Eventually (Ground.must (edge g.p.code)) (fun j => sourceOut j o) i) :
    Ground.Eventually (Ground.must Step) (fun u =>
      ∃ j, Reachable g.p.code i j ∧ sourceOut j o ∧ Final g before u j) t := by
  let b := boundaries before ok safe frozen
  have cut : b.cut t i := ⟨.start,start⟩
  refine Ground.transfer b.bridge (fun j => sourceOut j o) _ (fun h => source_final h)
    ?_ ?_ (.inl cut) run
  · intro x j rel out
    rcases rel with ⟨visit,done | ⟨s,w,_,rfl,_⟩⟩ | ⟨_,_,e,_⟩
    · exact .done _ ⟨_,visit,out,done⟩
    · cases o <;> contradiction
    · exact False.elim (source_final out e)
  · rintro x j rel ⟨_,e⟩
    rcases b.casesAt rel with ⟨_,out,_⟩ | ⟨_,_,_,seg,_⟩
    · exact False.elim (source_final out e)
    · exact .inr (segment_live seg)

end Oath.Wasm.Structural.Linear
