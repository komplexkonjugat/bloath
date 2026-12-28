import Oath.BIR.Generic.SafetyPlan

/- Induction is on concrete reachability, including repeated loop visits.
   The proof uses no bound on visit count and no convergence hypothesis
   about the search which proposed the cuts. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

variable {p : FrameCode} {pl : Plan} {s t : State} {targets : List Site} {w u : World}

theorem goto_head (ok : check p targets pl) (entry : s.id = p.entry) (root : s.saved = stack)
    (hit : pl.head b = some h) (sat : Satisfies h.start s m)
    (values : Matches s (fun x => (p.needs b).lookup x)) : Invariant p pl (s.goto b) m stack := by
  refine enter_head (s := s.goto b) ok ?_ root hit ⟨sat.live,sat.relations,sat.copies,sat.test,sat.storage⟩
    (fun x i get => values x i get)
  simp only [point,Stack.goto,Frame.goto,entry]

local instance : ReflBEq Nat where
  rfl := Nat.beq_refl _
local instance : LawfulBEq Nat where
  eq_of_beq := Nat.eq_of_beq_eq_true

theorem switch_destination {cases : List (Nat × Nat)} (hit : cases.lookup k = some b) :
    (k,b) ∈ cases := by
  obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  rw [eq]; exact List.mem_append_right l (.head _)

theorem exit_sound (ok : check p targets pl) (entry : s.id = p.entry) (root : s.saved = stack)
    (live : Holds a s w.memory) (hit : fetch p.code (point s) = some ins) (pass : pl.exits p a ins.action)
    (move : Wide p.code (.run s,w) (.run t,u)) (inside : stack.length ≤ t.saved.length) :
    Invariant p pl t u.memory stack := by
  have sat := live.sat
  have step := move.ordinary hit (by cases op : ins.action <;> first | rfl | rw [op] at pass; contradiction)
  have go (b : Nat) (run : execute p.code w.mode s w.memory ins =
      .tick (.run (s.goto b)) w.memory) : t = s.goto b ∧ u.memory = w.memory := by
    have eq := (tick_iff hit w run).mp step
    cases eq; exact ⟨rfl,rfl⟩
  have stop (reason : Exit) (run : execute p.code w.mode s w.memory ins =
      finish s w.memory reason) : False := by
    have eq := (tick_iff hit w run).mp step
    cases eq
  have jump {b : Nat} {data : Loc → Option Info} (vals : Matches s data)
      (cov : pl.destination p a.base data b) : Invariant p pl (s.goto b) w.memory stack := by
    obtain ⟨base,extra⟩ := Bool.and_eq_true_iff.mp cov
    obtain ⟨h,hh,sub⟩ := (Option.any_eq_true ..).mp base
    exact goto_head ok entry root hh (covers_state_sound sat sub) (coversData_sound vals extra)
  have branch {b c : Nat} {yes : Bool} (cov : pl.branch p a c yes b)
      (read : word s c = some yes.toNat) : Invariant p pl (s.goto b) w.memory stack := by
    obtain ⟨base,extra⟩ := Bool.and_eq_true_iff.mp cov
    obtain ⟨h,hh,sub⟩ := (Option.any_eq_true ..).mp base
    exact goto_head ok entry root hh (cover_edge_sound sat read sub) (coversData_sound live.values extra)
  cases op : ins.action <;> rw [op] at pass
  all_goals try exact False.elim (Bool.false_ne_true pass)
  case jump b =>
    obtain ⟨rfl,mem⟩ := go b (by simp only [execute,op])
    rw [mem]
    exact jump live.values pass
  case branch c y n =>
    obtain ⟨both,no⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨known,yes⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨i,get,bit⟩ := (Option.any_eq_true ..).mp known
    have live := sat.live _ _ get
    have bound := Nat.le_trans live.2.2 (of_decide_eq_true bit)
    rcases Nat.lt_or_eq_of_le bound with zero|one
    · have read := live.read.trans (congrArg some (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ zero)))
      obtain ⟨rfl,mem⟩ := go n (by simp [execute,op,read])
      rw [mem]
      exact branch no read
    · have read := live.read.trans (congrArg some one)
      obtain ⟨rfl,mem⟩ := go y (by simp only [execute,op,read,ite_true])
      rw [mem]
      exact branch yes read
  case switch x cases fallback =>
    obtain ⟨first,all⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨known,defaultEdge⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨i,get⟩ := Option.isSome_iff_exists.mp known
    have read := (sat.live _ _ get).read
    obtain ⟨rfl,mem⟩ := go ((cases.lookup (raw w.memory s (.reg x))).getD fallback)
      (by simp only [execute,op,read])
    rw [mem]
    cases found : cases.lookup (raw w.memory s (.reg x)) with
    | none => exact jump live.values defaultEdge
    | some b =>
      exact jump (live.active read) (List.all_eq_true.mp all _ (switch_destination found))
  case ret r =>
    have ready : ∃ v, s.frame.get (.reg r) = some v := by
      rcases Bool.or_eq_true_iff.mp pass with scalar|data
      · obtain ⟨_,get⟩ := Option.isSome_iff_exists.mp scalar
        exact ⟨_,(sat.live _ _ get).1⟩
      · obtain ⟨_,get⟩ := Option.isSome_iff_exists.mp data
        obtain ⟨_,read,_⟩ := live.values _ _ get
        exact ⟨_,read⟩
    obtain ⟨v,read⟩ := ready
    cases stack with
    | nil => exact False.elim (stop (.returned v) (by simp only [execute,op,read,root]))
    | cons caller rest =>
      cases (return_step hit op read root w _).mp step
      exact False.elim (Nat.not_succ_le_self _ inside)
  case trap k =>
    exact False.elim (stop (terminalExit p.code w.mode s k ins.origin) (by simp only [execute,op]))
  case interrupt =>
    have eq := (interrupt_step hit op w _).mp step
    rw [root] at eq
    cases stack <;> cases eq
    exact False.elim (Nat.not_succ_le_self _ inside)

def Executing (p : FrameCode) (pl : Plan) (s : State) (w : World) (stack : List (Saved Datum) := []) :=
  During p.closure (fun t u => Invariant p pl t u.memory stack) s w

theorem preserves (ok : check p targets pl) (inv : Executing p pl s w stack)
    (step : Wide p.code (.run s,w) (.run t,u)) (inside : stack.length ≤ t.saved.length) :
    Executing p pl t u stack := by
  cases inv with
  | inside _ _ tick rest => cases (tick _).mp step; exact rest
  | resumed inv =>
  obtain ⟨root,a,zs,pre,sat,pass⟩ := inv
  cases zs with
  | nil =>
    rw [scan] at pass
    obtain ⟨i,hit,exit⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp pass).2
    exact .resumed (exit_sound ok pre.definition root sat hit exit step inside)
  | cons z zs =>
    rw [scan] at pass
    obtain ⟨i,hit,rest⟩ := (Option.any_eq_true ..).mp pass
    obtain ⟨b,move,tail⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp rest).2
    apply ((advanceFacts_sound (w := w) sat hit move).2 t u step).bind
    rintro _ _ ⟨site,saved,live⟩
    refine .resumed ⟨saved.trans root,b,zs,?_,live,?_⟩
    · rw [site]; exact .row pre hit move
    · rw [site]; exact tail

theorem inductive_plan (ok : check p targets pl) (input : p.Input s w.memory)
    (visit : WideReachable p.code (.run s,w) (.run t,u)) : Executing p pl t u := by
  have all {j} (seen : WideReachable p.code (.run s,w) j) :
      ∀ v m, j = (.run v,m) → Executing p pl v m := by
    induction seen with
    | start => intro _ _ eq; cases eq; exact .resumed (start ok input)
    | @step i j _ move ih =>
      rintro v m rfl
      obtain ⟨ctl,world⟩ := i
      cases ctl with
      | run state => exact preserves ok (ih state world rfl) move (Nat.zero_le _)
      | stop => cases move with | canonical tick => obtain ⟨r,_⟩ := tick; exact nomatch r
  exact all visit t u rfl

theorem root_visit (ok : check p targets pl) (input : p.Input s w.memory)
    (visit : WideReachable p.code (.run s,w) (.run t,u)) (target : point t ∈ targets) :
    Invariant p pl t u.memory := by
  have all := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  have good := List.all_eq_true.mp all _ target
  have root : t.id = p.entry := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
  exact During.entry (inductive_plan ok input visit) root

theorem helper_guard (ok : check p targets pl) (input : p.Input s w.memory)
    (visit : WideReachable p.code (.run s,w) (.run t,u)) (away : t.id ≠ p.entry) :
    Guarded p.code t u.memory := by
  cases inductive_plan ok input visit with
  | inside _ safe => exact safe
  | resumed h =>
    obtain ⟨_,_,_,pre,_⟩ := h
    exact False.elim (away pre.definition)

theorem at_target (ok : check p targets pl) (inv : Invariant p pl s m stack)
    (target : point s ∈ targets) :
    ∃ i c mode, fetch p.code (point s) = some i ∧ i.action = .guard c mode ∧
      existing mode = pl.inferred ∧ Precondition c s m ∧ Maximum c mode s := by
  have same := (metadata ok).2.1
  have sel : pl.selected (point s) := decide_eq_true (same.symm ▸ target)
  obtain ⟨_,a,zs,_,sat,pass⟩ := inv
  cases zs with
  | nil => simp [scan,sel] at pass
  | cons z zs =>
    rw [scan] at pass
    obtain ⟨i,hit,rest⟩ := (Option.any_eq_true ..).mp pass
    obtain ⟨_,move,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp rest).2
    obtain ⟨c,mode,act,pre⟩ := (advanceFacts_sound (w := {memory := m}) sat hit move).1 sel
    have all := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
    have valid := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ target)).2
    rw [hit,Option.any_some,act] at valid
    refine ⟨i,c,mode,hit,act,of_decide_eq_true valid,pre,?_⟩
    rw [sel,act] at move
    exact selected_max sat.sat (selected_transfer move)

-- This statement also covers existing Proved tags. No promotion is
-- performed for those sites and the precondition still has to hold.
def Guards (p : FrameCode) (targets : List Site) (entry : Config) :=
  ∀ k ∈ targets, ∀ t u, ReachableAt p.code entry k t u → ∀ i c mode,
    fetch p.code k = some i → i.action = .guard c mode → Precondition c t u.memory

def WideGuards (p : FrameCode) (targets : List Site) (entry : Config) :=
  ∀ t u, WideReachable p.code entry (.run t,u) → point t ∈ targets → Guarded p.code t u.memory

theorem wide_guards (ok : check p targets pl) (input : p.Input s w.memory) :
    WideGuards p targets (.run s,w) := by
  intro t u visit mem i c mode hit op
  obtain ⟨j,d,_,got,act,_,pre⟩ := at_target ok (root_visit ok input visit mem) mem
  cases Option.some.inj (got.symm.trans hit)
  cases act.symm.trans op
  exact pre

theorem guards (ok : check p targets pl) (input : p.Input s w.memory) :
    Guards p targets (.run s,w) := by
  rintro k mem t u ⟨visit,rfl⟩
  exact fun i c mode hit act => (wide_guards ok input _ _ visit.wide mem i c mode hit act).1

theorem memory_sound {k : Container} (ok : check p targets pl) (input : p.Input s w.memory)
    (target : site ∈ targets) (seen : ReachableAt p.code (.run s,w) site t u)
    (hit : fetch p.code site = some i) (op : i.action = .guard (k.check slot ix r load) mode) :
    (∃ v, t.frame.get (.slot slot) = some v ∧ Typed u.memory (.slot slot) k v) ∧
    operand t 64 ix = some (raw u.memory t (.reg ix)) ∧
    raw u.memory t (.reg ix) < raw u.memory t (.slot slot) ∧
    Precondition (k.check slot ix r load) t u.memory := by
  have pre := guards ok input site target t u seen i _ mode hit op
  obtain ⟨visit,rfl⟩ := seen
  have sel : pl.selected (point t) := decide_eq_true ((metadata ok).2.1.symm ▸ target)
  obtain ⟨_,a,zs,_,sat,pass⟩ := root_visit ok input visit.wide target
  cases zs with
  | nil => simp [scan,sel] at pass
  | cons z zs =>
    rw [scan,hit,Option.any_some] at pass
    obtain ⟨_,move,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp pass).2
    rw [sel,op] at move
    obtain ⟨typed,index,lt,_⟩ := selected_access sat.sat (selected_transfer move)
    exact ⟨typed,index,lt,pre⟩

theorem sound (ok : check p targets pl) (input : p.Input s w.memory) :
    Safe p.code targets (.run s,w) :=
  fun k mem t u visit i c => guards ok input k mem t u visit i c .checked

theorem equivalent (ok : check p targets pl) (input : p.Input s w.memory) :
    Equivalent p.code (rewrite p.code targets) (.run s,w) :=
  simultaneous (sound ok input)

end Oath.BIR.Generic.Safety
