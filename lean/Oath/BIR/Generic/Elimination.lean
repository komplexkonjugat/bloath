import Oath.BIR.Generic.Machine

/- A batch is selected on the original code. Its obligations range over
   all finite prefixes of that code, including every resumption and back
   edge. There is no assumption about reaching a return instruction. -/
namespace Oath.BIR.Generic

set_option backward.match.sparseCases false

def promote (i : Instruction) : Instruction :=
  match i.action with
  | .guard c .checked => {i with action := .guard c .proved}
  | _ => i

def select (sites : List Site) (k : Site) (i : Instruction) :=
  if k ∈ sites then promote i else i

def rewrite (p : Code) (sites : List Site) : Code :=
  p.map fun (k,i) => (k,select sites k i)

theorem fetch_rewrite (p : Code) (sites : List Site) (k : Site) :
    fetch (rewrite p sites) k = (fetch p k).map (select sites k) := by
  induction p with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨j,i⟩ := row
    by_cases h : k = j
    · subst j; simp [fetch,rewrite,List.lookup]
    · simpa [fetch,rewrite,List.lookup,beq_eq_false_iff_ne.mpr h] using ih

theorem promote_idem (i : Instruction) : promote (promote i) = promote i := by
  cases h : i.action with
  | guard c b => cases b <;> simp [promote,h]
  | _ => simp [promote,h]

theorem blame_rewrite (p : Code) (sites : List Site) (s : State) (kind : Nat) (o : Origin) :
    blame (rewrite p sites) s kind o = blame p s kind o := by
  unfold blame
  split
  · cases s.saved with
    | nil => rfl
    | cons caller rest =>
      simp only [fetch_rewrite]
      cases fetch p _ with
      | none => rfl
      | some i =>
        simp only [Option.map_some,Option.bind_some,select]
        split
        · unfold promote; split <;> rfl
        · rfl
  · rfl

theorem execute_rewrite (p : Code) (sites : List Site) (mode : Mode) (s : State)
    (m : Memory) (i : Instruction) :
    execute (rewrite p sites) mode s m i = execute p mode s m i := by
  cases h : i.action <;> simp only [execute,h,terminalExit,blame_rewrite]

theorem compose (p : Code) (a b : List Site) :
    rewrite (rewrite p a) b = rewrite p (a ++ b) := by
  unfold rewrite
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨k,i⟩ _
  by_cases ha : k ∈ a <;> by_cases hb : k ∈ b <;>
    simp [select,ha,hb,promote_idem]

theorem same_set (p : Code) {a b : List Site} (same : ∀ k, k ∈ a ↔ k ∈ b) :
    rewrite p a = rewrite p b := by
  apply List.map_congr_left
  rintro ⟨k,i⟩ _
  simp only [select,same]

theorem commute (p : Code) (a b : List Site) :
    rewrite (rewrite p a) b = rewrite (rewrite p b) a := by
  rw [compose,compose]
  apply same_set
  intro k
  simp only [List.mem_append,or_comm]

inductive Reachable (p : Code) (entry : Config) : Config → Prop where
  | start : Reachable p entry entry
  | step : Reachable p entry i → Step (dispatch p) i j → Reachable p entry j

def ReachableAt (p : Code) (entry : Config) (k : Site) (s : State) (w : World) :=
  Reachable p entry (.run s,w) ∧ point s = k

def Safe (p : Code) (sites : List Site) (entry : Config) :=
  ∀ k ∈ sites, ∀ s w, ReachableAt p entry k s w → ∀ i c,
    fetch p k = some i → i.action = .guard c .checked → Precondition c s w.memory

theorem at_visit (safe : Safe p sites entry) (visit : Reachable p entry i) :
    dispatch (rewrite p sites) i = dispatch p i := by
  obtain ⟨ctl,w⟩ := i
  cases ctl with
  | stop => rfl
  | run s =>
    simp only [dispatch,fetch_rewrite]
    cases hit : fetch p (point s) with
    | none => rfl
    | some ins =>
      simp only [Option.map_some,select,execute_rewrite]
      by_cases mem : point s ∈ sites
      · rw [ite_eq_left mem]
        unfold promote
        split
        · next c eq =>
            have ok := safe _ mem _ _ ⟨visit,rfl⟩ _ _ hit eq
            simp only [execute,eq]
            exact replacement ok ins.origin
        · rfl
      · rw [ite_eq_right mem]

theorem step_iff (safe : Safe p sites entry) (visit : Reachable p entry i) (j : Config) :
    Step (dispatch (rewrite p sites)) i j ↔ Step (dispatch p) i j := by
  unfold Step
  rw [at_visit safe visit]

theorem reachable_iff (safe : Safe p sites entry) (i : Config) :
    Reachable (rewrite p sites) entry i ↔ Reachable p entry i := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ h ih => exact .step ih ((step_iff safe ih _).mp h)
  · intro h
    induction h with
    | start => exact .start
    | step prev h ih => exact .step ih ((step_iff safe prev _).mpr h)

def Infinite (p : Code) (entry : Config) (run : Nat → Config) :=
  run 0 = entry ∧ ∀ n, Step (dispatch p) (run n) (run (n+1))

theorem Infinite.visit (h : Infinite p entry run) (n : Nat) :
    Reachable p entry (run n) := by
  induction n with
  | zero => rw [h.1]; exact .start
  | succ n ih => exact .step ih (h.2 n)

theorem infinite_iff (safe : Safe p sites entry) (run : Nat → Config) :
    Infinite (rewrite p sites) entry run ↔ Infinite p entry run :=
  ⟨fun h => ⟨h.1,fun n =>
    (step_iff safe ((reachable_iff safe _).mp (h.visit n)) _).mp (h.2 n)⟩,
   fun h => ⟨h.1,fun n => (step_iff safe (h.visit n) _).mpr (h.2 n)⟩⟩

/- States include the suspended callers, physical memory, grants and
   complete interaction history. In particular a candidate cannot introduce
   a new ProofGap, hide a trap, or lose a divergent execution. -/
structure Equivalent (p q : Code) (entry : Config) : Prop where
  visits : ∀ i, Reachable q entry i ↔ Reachable p entry i
  packets : ∀ i, Reachable p entry i → dispatch q i = dispatch p i
  infinite : ∀ run, Infinite q entry run ↔ Infinite p entry run
  attribution : ∀ s kind o, blame q s kind o = blame p s kind o

theorem simultaneous (safe : Safe p sites entry) :
    Equivalent p (rewrite p sites) entry :=
  ⟨reachable_iff safe,fun _ => at_visit safe,infinite_iff safe,blame_rewrite p sites⟩

theorem no_new_gap (eq : Equivalent p q entry)
    (gap : Reachable q entry (.stop s (.proofGap o),w)) :
    Reachable p entry (.stop s (.proofGap o),w) := (eq.visits _).mp gap

end Oath.BIR.Generic
