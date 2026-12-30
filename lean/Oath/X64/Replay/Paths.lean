import Oath.X64.Replay.Batch
import Oath.X64.LLVM.Fallback.Build

namespace Oath.X64.Replay
open Oath.BIR.Generic
open Oath.Ground (Eventually must Path)
set_option backward.match.sparseCases false

def Answers (a : Model) (x : Words) (o : Outcome) :=
  ∃ j, a.post x j ∧ Structural.observe j = some o

def outcomes (p : Code) (i : Config) (o : Outcome) :=
  ∃ j, Visits (Wide p) i j ∧ Structural.observe j = some o

def calls (id : Nat) (ws : List Nat) (p : Code) : Ground.Spec Words Outcome :=
  ⟨fun _ => True,fun x => outcomes p (start id ws x)⟩

def Model.source (a : Model) : Ground.Spec Words Outcome := ⟨fun _ => True,Answers a⟩

theorem visited {r : Transition} (h : Path r i n j) : Visits r i j := by
  induction h with
  | nil => exact .start
  | more _ step ih => exact .step ih step

theorem terminal (h : Stopped i) (e : Wide p i j) : False := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact Oath.Source.Scalar.stopped e

private theorem transported (eq : EquivalentWide p q i) (seen : Visits (Wide p) i j) :
    Wide q j k ↔ Wide p j k := by
  have step : BIR.Generic.Step (dispatch q) j k ↔ BIR.Generic.Step (dispatch p) j k := by
    unfold BIR.Generic.Step; rw [eq.packets _ seen]
  simp only [wide_iff,step,eq.choices]

theorem progress (eq : EquivalentWide p q i) (h : Eventually (must (Wide p)) Stopped i) :
    Eventually (must (Wide q)) Stopped i := by
  suffices ∀ j, Visits (Wide p) i j → Eventually (must (Wide p)) Stopped j →
      Eventually (must (Wide q)) Stopped j from this i .start h
  intro j visit run
  induction run with
  | done _ endp => exact .done _ endp
  | step j mid move _ ih =>
    obtain ⟨⟨k,first⟩,all⟩ := move
    refine .step j (Wide q j) ⟨⟨k,(transported eq visit).mpr first⟩,fun _ e => e⟩ ?_
    intro u next
    have e := (transported eq visit).mp next
    exact ih _ (all _ e) (.step visit e)

structure ReleaseRun (a : Model) (x : Words) (p : Code) (i : Config) : Prop where
  reflects : ∀ o, outcomes p i o → Answers a x o
  live : a.terminates x → Eventually (must (Wide p)) Stopped i

theorem through_release (sim : Simulation m ws a) (sq : Square l ws m d) :
    Ground.Refines a.source (calls m.entry ws d.image.code) ∧
    ∀ x, ReleaseRun a x d.image.code (start m.entry ws x) := by
  have initial : Ground.Refines a.source (calls m.entry ws m.image.code) := by
    intro x _
    refine ⟨trivial,?_⟩
    rintro o ⟨j,seen,read⟩
    have reaches {u} (steps : Visits (Wide m.image.code) (start m.entry ws x) u) :
        ∃ n, Path (Wide m.image.code) (start m.entry ws x) n u := by
      induction steps with
      | start => exact ⟨_,.nil⟩
      | step _ e ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.more h e⟩
    obtain ⟨n,h⟩ := reaches seen
    obtain ⟨c,w⟩ := j
    cases c with
    | run => contradiction
    | stop => exact ⟨_,sim.returns x n _ h ⟨_,_,_,rfl⟩,read⟩
  have edited : Ground.Refines (calls m.entry ws m.image.code) (calls m.entry ws d.image.code) := by
    intro x _
    exact ⟨trivial,fun _ ⟨j,steps,out⟩ => ⟨j,((sq.paths x).visits _).mp steps,out⟩⟩
  have composed := initial.trans edited
  exact ⟨composed,fun x => ⟨(composed x trivial).2,fun h => progress (sq.paths x) (sim.progress x h)⟩⟩

-- A stop must exist on terminating inputs, in addition to the universal
-- claim over all returns. The target state can be a machine or a machine
-- with a stack of saved call frames.
structure Invocation {T : Type} (a : Model) (x : Words) (edge : T → T → Prop)
    (initial : T) (done : T → Prop) (read : T → Outcome → Prop) : Prop where
  returns : ∀ n t, Path edge initial n t → done t → ∃ o, read t o ∧ Answers a x o
  live : a.terminates x → Eventually (must edge) done initial

theorem Invocation.produces {T : Type} {edge : T → T → Prop}
    {initial : T} {done : T → Prop} {read : T → Outcome → Prop}
    (h : Invocation a x edge initial done read) (term : a.terminates x) :
    ∃ n t o, Path edge initial n t ∧ done t ∧ read t o ∧ Answers a x o := by
  have reach {i} (run : Eventually (must edge) done i) : ∃ n t, Path edge i n t ∧ done t := by
    induction run with
    | done _ e => exact ⟨0,_,.nil,e⟩
    | step _ _ move _ ih =>
      obtain ⟨⟨_,e⟩,all⟩ := move
      obtain ⟨_,_,rest,last⟩ := ih _ (all _ e)
      exact ⟨_,_,Ground.join (.more .nil e) rest,last⟩
  obtain ⟨_,_,path,last⟩ := reach (h.live term)
  obtain ⟨_,report,same⟩ := h.returns _ _ path last
  exact ⟨_,_,_,path,last,report,same⟩

def widen {T : Type} {step : T → T → Prop} {p : Code} {r : Transition}
    (l : Ground.Link step r) (sub : ∀ {i j}, r i j → Wide p i j) :
    Ground.Link step (Wide p) where
  rel := l.rel
  rank := l.rank
  next rel step := by
    obtain ⟨n,j,path,after,drop⟩ := l.next rel step
    have lift {i j n} (h : Path r i n j) : Path (Wide p) i n j := by
      induction h with
      | nil => exact .nil
      | more _ e ih => exact .more ih (sub e)
    exact ⟨n,j,lift path,after,drop⟩

-- Lift a ranked monitor to a terminating native invocation. When the
-- source has already stopped, every residual epilogue edge lowers rank.
theorem drain {T : Type} {t : T} {step : T → T → Prop} {p : Code}
    (l : Ground.Link step (Wide p)) (done : T → Prop)
    (ready : ∀ t i, l.rel t i → done t ∨ ∃ u, step t u)
    (rel : l.rel t i) (ends : Eventually (must (Wide p)) Stopped i) :
    Eventually (must step) done t := by
  refine Ground.transfer l Stopped done (fun h => terminal h) ?_ (fun h _ => ready _ _ h) rel ends
  intro u j h halt
  have next (z) (r : l.rel z j) : done z ∨
      must step z (fun y => l.rel y j ∧ l.rank y j < l.rank z j) := by
    rcases ready z j r with ok|enabled
    · exact .inl ok
    refine .inr ⟨enabled,?_⟩
    intro y e
    obtain ⟨_,_,path,after,drop⟩ := l.next r e
    rcases Ground.first path with ⟨zero,rfl⟩|⟨_,_,bad,_⟩
    · exact ⟨after,drop zero⟩
    exact False.elim (terminal halt bad)
  exact eventually_map (fun _ q => q.2)
    (Ground.block (fun z => l.rel z j) done (fun z => l.rank z j) next u h).1

end Oath.X64.Replay
