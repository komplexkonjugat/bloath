import Oath.Wasm.Wrappers.Transfer

namespace Oath.Wasm.Structural.Wrappers
open Linear
open BIR.Generic (Datum Config World Instruction Reachable Execution)
open Ground (Eventually must)
set_option backward.match.sparseCases false

variable {g : Image} {b : Table} {root : Nat} {m : Module} {before : Memory}
  {i j : Config} {l : Layout} {c : Site} {h : Point} {ls : Locals} {fs : List Frame}
  {r : Ram} {saved : SavedFrames} {f : BIR.Frame Datum} {row : Instruction} {cmd : Cmd}
  {rest : List Instr} {w : World} {s : BIR.Generic.State} {fuel : Nat} {t u : State}
  {e : BIR.Generic.Exit}

theorem command (ok : linkedOK g b m) (a : Mounted g b m saved l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls f.get)
    (stack : Chain g b m root l.id {r with sp := r.sp+(g.plan l).size} saved fs)
    (keep : Untouched g.space before r.mem)
    (hit : BIR.Generic.fetch g.p.code ⟨l.id,f.block,f.pc⟩ = some row)
    (ready : readyAt b (owner g saved) l c row.origin rest h cmd)
    (cont : cmd.continues → scan g b (owner g saved) l h c f.block fuel (f.pc+1) rest)
    (effect : Performs g l c r ls ⟨l.id,f,saved⟩ w row.origin cmd j) :
    Advances g b m root before (r.run c ls fs (code b (owner g saved) l row.origin cmd ++ rest) []) j := by
  have room := Nat.le_trans win.space (Nat.le_trans (Nat.le_add_right ..) win.high)
  have coldLink : coldOK c.m b.handler := by
    rw [a.same]
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  induction effect with
  | next flow patch updated =>
    obtain ⟨both,post⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨checks,mid⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨after,_,go⟩ := flow.run env checks mid
    rw [code,Cmd.code,List.append_assoc]
    refine ⟨_,.one (go (.last (issuing (after.typed (xs := []) mid) (after.typed (xs := []) post) rfl rfl))),
      .live (.row a after (win.patch patch) updated
        (stack.preserve patch win.low (Nat.le_refl _)) (cont rfl) ?_ (fun seg => seg))⟩
    intro i hi
    exact (patch.outside _ (.inl (Nat.lt_of_lt_of_le hi win.low))).trans (keep i hi)
  | jump flow updated pc mem =>
    simp only [readyAt,Cmd.readyAt,Bool.and_eq_true_iff,decide_eq_true_eq] at ready
    obtain ⟨⟨⟨checks,mid⟩,target⟩,post⟩ := ready
    obtain ⟨after,_,go⟩ := flow.run env checks mid
    have next := after.move a.head.1 (a.head.2.trans a.same.symm)
    rw [code,Cmd.code,List.append_assoc]
    exact ⟨_,.one (go (.last (issuing (after.typed (xs := []) mid) (next.typed (xs := []) post) rfl
      (Linear.restart target)))),.live (routeTo a after win updated stack mem pc keep (fun seg => seg))⟩
  | call args small mem index len charge dest =>
    exact call ok a env win live stack keep hit ready (cont rfl) args small mem index len charge dest
  | ret flow small =>
    obtain ⟨checks,post⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨after,_,go⟩ := flow.run env checks post
    rw [code,Cmd.code,List.append_assoc]
    exact Advances.prepend go (finish a after stack small keep post)
  | fail =>
    exact fault_transfer stack keep hit (shared env room coldLink ready)
  | pass test _ ih =>
    obtain ⟨gate,valid⟩ := Bool.and_eq_true_iff.mp ready
    rw [code,List.append_assoc]
    exact Advances.prepend (gate_pass env gate test) (ih valid cont)
  | stop flow =>
    rw [code,List.append_assoc]
    exact fault_transfer stack keep hit (gate_fail env room coldLink (Bool.and_eq_true_iff.mp ready).1 flow)

def Supported (v : BIR.Generic.Exit) :=
  v ≠ .unsupported ∧ ∀ o, v ≠ .proofGap o

theorem defined (run : Execution g.p.code i e) (out : Supported e)
    (visit : Reachable g.p.code i (.run s,w)) (hit : BIR.Generic.fetch g.p.code (BIR.Generic.point s) = some row) :
    Defined g.p s w row := by
  constructor
  · intro payload req
    apply run.no_request (payload := payload) visit
    simp only [BIR.Generic.dispatch,hit,req]; rfl
  · intro stop
    exact out.1 (run.unique (.step visit ((BIR.Generic.tick_iff hit w stop).mpr rfl))).symm
  · intro stop
    exact out.2 _ (run.unique (.step visit ((BIR.Generic.tick_iff hit w stop).mpr rfl))).symm

theorem advance (ok : linkedOK g b m) (run : Execution g.p.code i e) (out : Supported e)
    (visit : Reachable g.p.code i (.run s,w)) (atRow : Running g b m root before t s)
    (move : edge g.p.code (.run s,w) j) : Advances g b m root before t j := by
  cases atRow with
  | @row l h c r ls fs frame saved rest fuel _ a env win live stack ready keep lead =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨row,hit,after⟩ := any_some ready
      obtain ⟨cmd,low,body⟩ := any_some after
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true] at body
      obtain ⟨⟨⟨dest,code⟩,valid⟩,cont⟩ := body
      have atSite : Row g l c r ls ⟨l.id,frame,saved⟩ w row :=
        ⟨hit,defined run out visit hit,dest,win.toWindow,live,a.arity,a.locals⟩
      obtain ⟨j',step,effect⟩ := row_effect atSite low
      have same : j = j' := by
        obtain ⟨_,_,tick⟩ := run.closed visit
        unfold edge BIR.Generic.Step at step move
        rw [tick] at step move
        obtain ⟨_,rfl⟩ := step
        obtain ⟨_,rfl⟩ := move
        rfl
      subst j'
      apply Advances.prepend lead
      conv => arg 6; arg 5; rw [code]
      exact command (fuel := fuel) ok a env win live stack keep hit valid
        (fun more => cont.resolve_left (by simp [more])) effect

def Prefix (t u : State) :=
  ∀ goal, Eventually (must Step) goal u → Eventually (must Step) goal t

theorem segment (seg : Segment t u) : Prefix t u := by
  intro goal done
  have tick {x y : State} (h : issue x = some (.tick y)) (tail : Eventually (must Step) goal y) :
      Eventually (must Step) goal x :=
    .step _ (fun z => z = y) ⟨⟨_,_,h,.tick⟩,fun z => (tick_exact h z).mp⟩ (fun _ eq => eq.symm ▸ tail)
  induction seg with
  | last h => exact tick h done
  | more h _ _ ih => exact tick h (ih done)

theorem Travel.run (path : Travel t u) : Prefix t u := by
  cases path with
  | one h => exact segment h
  | two first last => exact fun goal tail => segment first goal (segment last goal tail)

-- Transfer any designated reachable state of the original execution.
-- In particular, the stopped function ID is fixed by the caller of this
-- theorem; it is not guessed from a target trap or an existential witness.
theorem transfer (ok : linkedOK g b m) (run : Execution g.p.code i e) (out : Supported e)
    (start : Aligned g b m root before t i) (visit : Reachable g.p.code i j) :
    ∃ u, Prefix t u ∧ Aligned g b m root before u j := by
  induction visit with
  | start => exact ⟨_,fun _ h => h,start⟩
  | step prev move ih =>
    obtain ⟨u,first,align⟩ := ih
    cases align with
    | live atRow =>
      obtain ⟨v,path,next⟩ := advance ok run out prev atRow move
      exact ⟨v,fun goal tail => first goal (path.run goal tail),next⟩
    | word | denial | trap => obtain ⟨r,_⟩ := move; exact nomatch r

end Oath.Wasm.Structural.Wrappers
