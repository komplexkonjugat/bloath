import Oath.BIR.Generic.Calls

/- The continuation stack and the saved permission scopes grow and
   shrink together, including calls to the current definition, callbacks
   and interrupts. A stop retains the faulting frame for diagnostics but
   cannot retain suspended permissions. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

def Aligned : Control → Memory → Prop
  | .run s,m => s.saved.length = m.callers.length
  | .stop ..,m => m.callers = [] ∧ m.loans.saved = []

theorem leave_depth {s : State} {m : Memory} (ok : Aligned (.run s) m)
    (stack : s.saved = caller::rest) (v : Datum) :
    Aligned (.run (caller.resume rest v)) m.leave := by
  change s.saved.length = m.callers.length at ok
  rw [stack] at ok
  cases h : m.callers with
  | nil => rw [h] at ok; contradiction
  | cons head tail =>
    rw [h] at ok
    simp only [Aligned,Saved.resume,Memory.leave,h]
    exact Nat.succ.inj ok

theorem Reply.aligned {s : State} {m : Memory} (ok : Aligned (.run s) m) (r : Reply) :
    Aligned ((r.resolve m).1.next s) (r.update m) := by
  simp only [update,resolve]
  cases r.permissions.foldlM Permission.apply (r.transfer.scope m).loans with
  | none => exact ⟨rfl,rfl⟩
  | some l =>
    cases r.transfer with
    | invoke => exact congrArg Nat.succ (show s.saved.length = m.callers.length from ok)
    | resume | wait => exact ok
    | exit => exact ⟨rfl,rfl⟩

theorem guard_depth {s : State} {m : Memory} {c : Check} (ok : Aligned (.run s) m)
    (success : c.eval s m = some (.ok (t,u))) : Aligned (.run t) u := by
  cases c with
  | store slot ix src shape =>
    simp [Check.eval,Option.bind_eq_some_iff] at success
    obtain ⟨a,live,put,store,_,_,_,_,result⟩ := success
    split at result <;> try contradiction
    cases hx : s.frame.get (.slot slot) with
    | none => simp [view,hx] at live
    | some v =>
      cases v <;> simp [view,hx,guard,Option.bind_eq_some_iff,-not_and] at live
      · obtain ⟨_,rfl⟩ := live
        cases store; cases result; exact ok
      · obtain ⟨_,rfl⟩ := live; contradiction
      · obtain ⟨_,_,_,rfl⟩ := live
        cases store; cases result; exact ok
  | bufSet slot ix src width shared =>
    simp [Check.eval,Option.bind_eq_some_iff] at success
    obtain ⟨a,live,_,_,_,_,result⟩ := success
    split at result <;> try contradiction
    cases hx : s.frame.get (.slot slot) with
    | none => simp [bufferView,hx] at live
    | some v =>
      cases v <;> simp [bufferView,hx,guard,Option.bind_eq_some_iff,-not_and] at live
      · obtain ⟨_,rfl⟩ := live
        cases result; exact ok
      · obtain ⟨_,_,_,rfl⟩ := live
        cases result; exact ok
  | _ =>
    obtain ⟨_,stack,rfl⟩ := V31.guard_frame (mode := .checked) success trivial
    simp only [Aligned,stack]
    exact ok

def Balanced {s : State} : Packets.Op (.run s) → Prop
  | .tick ctl m => Aligned ctl m
  | .assign .. | .request .. | .interrupt .. => True

theorem checked_depth {s : State} {m : Memory} (ok : Aligned (.run s) m)
    (o : Origin) (c : Check) (b : Bounds) : Balanced (checked s m o c b) := by
  have ready : Balanced (checked.resolve s m o c b) := by
    unfold checked.resolve
    cases h : c.eval s m with
    | none => cases c <;> first | exact ⟨rfl,rfl⟩ | trivial
    | some res =>
      cases res with
      | error => exact ⟨rfl,rfl⟩
      | ok pair => cases pair; exact guard_depth ok h
  cases b with
  | indexMax =>
    simp only [checked]
    split <;> try exact ⟨rfl,rfl⟩
    split <;> first | exact ⟨rfl,rfl⟩ | exact ready
  | _ => exact ready

theorem execute_depth {s : State} {m : Memory} (ok : Aligned (.run s) m)
    (p : Code) (mode : Mode) (i : Instruction) : Balanced (execute p mode s m i) := by
  cases op : i.action <;> simp only [execute,op]
  case guard => exact checked_depth ok ..
  case resize =>
    split
    · unfold BufferResult.commit; split <;> exact ok
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  case ret =>
    split
    · exact ⟨rfl,rfl⟩
    · next v caller rest _ stack => exact leave_depth ok stack v
    · exact ⟨rfl,rfl⟩
  case direct =>
    split
    · exact congrArg Nat.succ (show s.saved.length = m.callers.length from ok)
    · trivial
  all_goals
    repeat' split
    all_goals first | exact ok | exact ⟨rfl,rfl⟩ | trivial

theorem Balanced.next {s : State} {w : World} {pkt : Packets.Op (.run s)}
    (balanced : Balanced pkt) (ok : Aligned (.run s) w.memory) (r : Packets.Answer pkt) :
    let j := Packets.machine.next (i := (.run s,w)) pkt r
    Aligned j.1 j.2.memory := by
  cases pkt with
  | tick => exact balanced
  | assign => exact ok
  | request => exact Reply.aligned ok r
  | interrupt =>
    simp only [Packets.machine,Scope.track,Packets.core,Packets.update,Packets.next]
    cases h : s.saved with
    | nil => exact ⟨rfl,rfl⟩
    | cons => exact leave_depth ok h (.word 0)

theorem step_depth {i j : Config} (ok : Aligned i.1 i.2.memory) (step : Step (dispatch p) i j) :
    Aligned j.1 j.2.memory := by
  obtain ⟨ctl,w⟩ := i
  obtain ⟨r,rfl⟩ := step
  cases ctl with
  | stop => cases r
  | run s =>
    have balanced : Balanced (dispatch p (.run s,w)) := by
      simp only [dispatch]
      cases fetch p (point s) with
      | none => exact ⟨rfl,rfl⟩
      | some ins => exact execute_depth (s := s) (m := w.memory) ok p w.mode ins
    exact balanced.next (w := w) ok r

theorem reachable_depth {entry j : Config} (start : Aligned entry.1 entry.2.memory)
    (path : Reachable p entry j) : Aligned j.1 j.2.memory := by
  induction path with
  | start => exact start
  | step _ next ih => exact step_depth ih next

end Oath.BIR.Generic
