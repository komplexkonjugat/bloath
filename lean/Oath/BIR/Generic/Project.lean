import Oath.BIR.Generic.CallEdits
import Oath.BIR.Generic.ScalarExecution
import Oath.BIR.Generic.SafetyAuthorization

/- The consumer chooses the roots and the full physical request list.
   Both sources of evidence must cover the entire list on the same input.
   A plan's own candidate is used only to recover its checked selection. -/
namespace Oath.BIR.Generic.Batch
set_option backward.match.sparseCases false

variable {p : V31.Image} {m : V31.Module} {f : Safety.FrameCode}
  {rs selected : List Request} {roots : Config → Prop}

-- A family can have any consumer index (exports, callers, contracts).
-- Every member must already cover the same complete request list.
theorem Covers.union {α : Type u} {domains : α → Config → Prop}
    (proofs : ∀ a, Covers code rs (domains a) policy) :
    Covers code rs (fun e => ∃ a, domains a e) policy := by
  rintro e ⟨a,root⟩
  exact proofs a e root

-- A closed total execution cannot by itself predict the continuation
-- after a different payload. Re-establish totality at every such write.
def Stable (code : Code) (entry : Config) :=
  ∀ i op a b j, WideReachable code entry i → Offers code i op a b j → Scalar.Total code j

theorem ordinary (plain : code.all fun row => !row.2.action.floating) : Stable code e := by
  rintro _ op a b j _ ⟨s,w,t,rfl,out,_⟩
  obtain ⟨i,hit,h⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨xs,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have flag := List.all_eq_true.mp plain (point s,i) (by rw [eq]; exact List.mem_append_right xs (.head _))
  simp at flag
  rw [flag] at h
  contradiction

theorem total (bytes : Exact p rs src dst) (run : Scalar.Total p.code e)
    (stable : Stable p.code e) : Keeps (Wide p.code) (Guards rs) e := by
  have every {j} (seen : WideReachable p.code e j) : Scalar.Total p.code j := by
    induction seen with
    | start => exact run
    | step prev move ih =>
      rcases wide_iff.mp move with step|⟨op,a,b,offered⟩
      · obtain ⟨v,h,normal⟩ := ih
        exact ⟨v,h.next step,normal⟩
      · exact stable _ _ _ _ _ prev offered
  rintro ⟨ctl,w⟩ seen
  cases ctl with
  | stop => exact True.intro
  | run s =>
    obtain ⟨v,h,normal⟩ := every seen
    have good : (∃ x, v = .returned x) ∨ v = .denied := by
      cases v with
      | returned x => exact .inl ⟨x,rfl⟩
      | denied => exact .inr rfl
      | _ => exact False.elim normal
    exact fun r mem site => bytes.authorized (h.prefix_safe good _) r mem s w ⟨.start,site⟩

def Inputs (f : Safety.FrameCode) (e : Config) :=
  ∃ args w, f.Arguments args w.memory ∧ e = (.run (f.initialState args []),w)

-- The original guard inventory also proves checks in called bodies.
-- Match each *additional* request against its own decoded instruction.
theorem extend {step : Transition} (bytes : Exact m.image (selected ++ rs) src dst)
    (bound : Safety.Bound name src part selected m f)
    (own : Keeps step (Guards selected) e)
    (all : Keeps step (Safety.AllGuards f) e) : Keeps step (Guards (selected ++ rs)) e := by
  rintro ⟨ctl,w⟩ seen
  cases ctl with
  | stop => exact True.intro
  | run s =>
    intro r mem site
    rcases List.mem_append.mp mem with here|other
    · exact own _ seen r here site
    · obtain ⟨_,i,_,hit,coords,_⟩ := bytes.located r mem
      rw [← bound.subject.2.1,← site] at hit
      exact (all _ seen i _ _ hit coords.2.2.2.2.2.2.1).1

theorem flow (ok : Safety.authorize name src part plans selected)
    (batch : validate (selected ++ rs) src dst) :
    ∃ m f, Safety.Bound name src part selected m f ∧
      Covers m.image.code (selected ++ rs) (Inputs f) ∧
      ∀ args (w : World), f.Arguments args w.memory → ∀ stack,
        Keeps (Safety.Within m.image.code stack.length) (Guards (selected ++ rs))
          (.run (f.initialState args stack),w) := by
  obtain ⟨m,f,b,proof⟩ := Safety.flow_authorized ok
  obtain ⟨p,hp,_,bytes⟩ := validated batch
  cases Option.some.inj (hp.symm.trans b.subject.1)
  refine ⟨m,f,b,?_,?_⟩
  · rintro _ ⟨args,w,typed,rfl⟩
    apply extend bytes b (proof args w typed).1
    rw [← b.subject.2.1]
    exact b.complete.root typed
  · intro args w typed stack
    apply extend bytes b ((proof args w typed).2 stack)
    rw [← b.subject.2.1]
    exact b.complete.callers typed stack

theorem project (ok : Safety.authorize name src part plans selected)
    (batch : validate (selected ++ rs) src dst)
    (closed : ∀ p, V31.decode src = some p → ∀ e, roots e →
      Scalar.Total p.code e ∧ Stable p.code e) :
    ∃ m f q, Safety.Bound name src part selected m f ∧ V31.decode dst = some q ∧
      Exact m.image (selected ++ rs) src dst ∧ q = candidate m.image (selected ++ rs) ∧
      ∀ e, roots e ∨ Inputs f e → Equivalent m.image.code q.code e ∧ EquivalentWide m.image.code q.code e := by
  obtain ⟨m,f,b,localProof,_⟩ := flow ok batch
  have cover (p : V31.Image) (old : V31.decode src = some p)
      (bytes : Exact p (selected ++ rs) src dst) :
      Covers p.code (selected ++ rs) (fun e => roots e ∨ Inputs f e) := by
    cases Option.some.inj (old.symm.trans b.subject.1)
    intro e root
    rcases root with inside|typed
    · obtain ⟨run,stable⟩ := closed _ old e inside
      exact total bytes run stable
    · exact localProof e typed
  obtain ⟨p,q,hp,hq,bytes,edit,all⟩ := sound batch cover
  cases Option.some.inj (hp.symm.trans b.subject.1)
  exact ⟨m,f,q,b,hq,bytes,edit,all⟩

end Oath.BIR.Generic.Batch
