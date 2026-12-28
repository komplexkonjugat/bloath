import Oath.BIR.Generic.SafetyPlan

/- Induction is on concrete reachability, including repeated loop visits.
   The proof uses no bound on visit count and no convergence hypothesis
   about the search which proposed the cuts. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

variable {p : FrameCode} {pl : Plan} {s t : State} {targets : List Site} {w u : World}

theorem goto_head (ok : check p targets pl) (entry : s.id = p.entry) (root : s.saved = [])
    (hit : pl.head b = some h) (sat : Satisfies h.start s) : Invariant p pl (s.goto b) := by
  refine enter_head (s := s.goto b) ok ?_ root hit ⟨sat.live,sat.relations,sat.copies,sat.test⟩
  simp only [point,Stack.goto,Frame.goto,entry]

theorem switch_destination {cases : List (Nat × Nat)} (hit : cases.lookup k = some b) :
    ∃ n, (n,b) ∈ cases := by
  induction cases with
  | nil => contradiction
  | cons pair more ih =>
    obtain ⟨n,d⟩ := pair
    rw [List.lookup] at hit
    split at hit
    · cases hit; exact ⟨n,.head _⟩
    · obtain ⟨j,mem⟩ := ih hit
      exact ⟨j,.tail _ mem⟩

theorem exit_sound (ok : check p targets pl) (entry : s.id = p.entry) (root : s.saved = [])
    (sat : Satisfies a s) (hit : fetch p.code (point s) = some ins) (pass : pl.exits a ins.action)
    (step : Step (dispatch p.code) (.run s,w) (.run t,u)) : Invariant p pl t := by
  have go (b : Nat) (run : execute p.code w.mode s w.memory ins =
      .tick (.run (s.goto b)) w.memory) : t = s.goto b := by
    have eq := (tick_iff hit w run).mp step
    cases eq; rfl
  have stop (reason : Exit) (run : execute p.code w.mode s w.memory ins =
      finish s w.memory reason) : False := by
    have eq := (tick_iff hit w run).mp step
    cases eq
  have jump {b : Nat} (cov : pl.cover a b) : Invariant p pl (s.goto b) := by
    obtain ⟨h,hh,sub⟩ := (Option.any_eq_true ..).mp cov
    exact goto_head ok entry root hh (covers_state_sound sat sub)
  have branch {b c : Nat} {yes : Bool} (cov : pl.branch a c yes b)
      (read : word s c = some yes.toNat) : Invariant p pl (s.goto b) := by
    obtain ⟨h,hh,sub⟩ := (Option.any_eq_true ..).mp cov
    exact goto_head ok entry root hh (cover_edge_sound sat read sub)
  cases op : ins.action <;> rw [op] at pass
  all_goals try exact False.elim (Bool.false_ne_true pass)
  case jump b =>
    rw [go b (by simp only [execute,op])]
    exact jump pass
  case branch c y n =>
    obtain ⟨both,no⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨known,yes⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨i,get,bit⟩ := (Option.any_eq_true ..).mp known
    have live := sat.live _ _ get
    have bound := Nat.le_trans live.2.2 (of_decide_eq_true bit)
    rcases Nat.lt_or_eq_of_le bound with zero|one
    · have read := live.read.trans (congrArg some (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ zero)))
      rw [go n (by simp [execute,op,read])]
      exact branch no read
    · have read := live.read.trans (congrArg some one)
      rw [go y (by simp only [execute,op,read,ite_true])]
      exact branch yes read
  case switch x cases fallback =>
    obtain ⟨first,all⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨known,defaultEdge⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨i,get⟩ := Option.isSome_iff_exists.mp known
    have read := (sat.live _ _ get).read
    rw [go ((cases.lookup (raw s (.reg x))).getD fallback) (by simp only [execute,op,read])]
    cases found : cases.lookup (raw s (.reg x)) with
    | none => exact jump defaultEdge
    | some b =>
      obtain ⟨_,mem⟩ := switch_destination found
      exact jump (List.all_eq_true.mp all _ mem)
  case ret r =>
    obtain ⟨i,get⟩ := Option.isSome_iff_exists.mp pass
    have read := (sat.live _ _ get).1
    exact False.elim (stop (.returned (.word (raw s (.reg r)))) (by simp only [execute,op,read,root]))
  case trap k =>
    exact False.elim (stop (terminalExit p.code w.mode s k ins.origin) (by simp only [execute,op]))
  case interrupt =>
    have intr : dispatch p.code (.run s,w) = Packets.Op.interrupt ins.origin := by
      simp only [dispatch,hit,execute,op]; rfl
    unfold Step at step
    rw [intr] at step
    obtain ⟨_,eq⟩ := step
    have ctrl := congrArg Prod.fst eq
    change (match s.saved with
      | [] => Control.stop s (.interrupt ins.origin)
      | caller::rest => .run (caller.resume rest (.word 0))) = .run t at ctrl
    rw [root] at ctrl; contradiction

theorem preserves (ok : check p targets pl) (inv : Invariant p pl s)
    (step : Step (dispatch p.code) (.run s,w) (.run t,u)) : Invariant p pl t := by
  obtain ⟨root,a,zs,pre,sat,pass⟩ := inv
  cases zs with
  | nil =>
    rw [scan] at pass
    obtain ⟨i,hit,exit⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp pass).2
    exact exit_sound ok pre.definition root sat hit exit step
  | cons z zs =>
    rw [scan] at pass
    obtain ⟨i,hit,rest⟩ := (Option.any_eq_true ..).mp pass
    obtain ⟨b,move,tail⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp rest).2
    obtain ⟨site,saved,live⟩ := (transfer_sound sat hit move w).2 t u step
    refine ⟨saved.trans root,b,zs,?_,live,?_⟩
    · rw [site]; exact .row pre hit move
    · rw [site]; exact tail

theorem inductive_plan (ok : check p targets pl) (input : p.Input s)
    (visit : Reachable p.code (.run s,w) (.run t,u)) : Invariant p pl t := by
  have all {j} (seen : Reachable p.code (.run s,w) j) :
      ∀ v m, j = (.run v,m) → Invariant p pl v := by
    induction seen with
    | start => intro _ _ eq; cases eq; exact start ok input
    | @step i j _ move ih =>
      rintro v m rfl
      obtain ⟨ctl,world⟩ := i
      cases ctl with
      | run state => exact preserves ok (ih state world rfl) move
      | stop => obtain ⟨r,_⟩ := move; exact nomatch r
  exact all visit t u rfl

theorem at_target (ok : check p targets pl) (inv : Invariant p pl s)
    (target : point s ∈ targets) (m : Memory) :
    ∃ i c, fetch p.code (point s) = some i ∧ i.action = .guard c .checked ∧ Precondition c s m := by
  have same := (metadata ok).2.1
  have sel : pl.selected (point s) := decide_eq_true (same.symm ▸ target)
  obtain ⟨_,a,zs,_,sat,pass⟩ := inv
  cases zs with
  | nil => simp [scan,sel] at pass
  | cons z zs =>
    rw [scan] at pass
    obtain ⟨i,hit,rest⟩ := (Option.any_eq_true ..).mp pass
    obtain ⟨_,move,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp rest).2
    obtain ⟨e,ev,_⟩ := Option.bind_eq_some_iff.mp move
    obtain ⟨c,act,pre⟩ := (evaluate_sound sat ev p.code {memory := m}).1 sel
    exact ⟨i,c,hit,act,pre⟩

theorem sound (ok : check p targets pl) (input : p.Input s) (w : World) :
    Safe p.code targets (.run s,w) := by
  rintro k mem t u ⟨visit,rfl⟩ i c hit op
  obtain ⟨j,d,got,act,pre⟩ := at_target ok (inductive_plan ok input visit) mem u.memory
  cases Option.some.inj (got.symm.trans hit)
  cases Action.guard.inj (act.symm.trans op) |>.1
  exact pre

theorem equivalent (ok : check p targets pl) (input : p.Input s) (w : World) :
    Equivalent p.code (rewrite p.code targets) (.run s,w) :=
  simultaneous (sound ok input w)

end Oath.BIR.Generic.Safety
