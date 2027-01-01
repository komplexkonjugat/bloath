import Oath.BIR.Generic.ImmutableTotal
import Oath.BIR.Generic.CallEdits

/- The verifier and linked export can have different absolute offsets.
   The export comparison retains every instruction, including the target,
   argument bindings, physical frame, and origin used for blame. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Execution.transport (h : Execution p entry e)
    (same : ∀ i, Reachable p entry i → dispatch q i = dispatch p i) :
    Execution q entry e := by
  have go {i} (run : Execution p i e) (visit : Reachable p entry i) : Execution q i e := by
    clear h
    induction run with
    | done => exact .done
    | tick step _ ih =>
      refine .tick ((same _ visit).trans step) (ih (.step visit ?_))
      unfold Step
      rw [step]
      exact ⟨(),rfl⟩
  exact go h .start

namespace Immutable

def unlocated (i : Instruction) : Instruction :=
  {action := i.action, origin := i.origin, frame := i.frame}

def relative (p : Code) := p.map fun (k,i) => (k,unlocated i)

theorem fetch_relative (p : Code) (k : Site) :
    fetch (relative p) k = (fetch p k).map unlocated := by
  induction p with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨j,i⟩ := row
    by_cases h : k = j
    · subst j; simp [fetch,relative,List.lookup]
    · simpa [fetch,relative,List.lookup,beq_eq_false_iff_ne.mpr h] using ih

theorem blame_relative (p : Code) (s : State) (kind : Nat) (o : Origin) :
    blame (relative p) s kind o = blame p s kind o := by
  unfold blame
  split
  · cases s.saved with
    | nil => rfl
    | cons =>
      simp only [fetch_relative]
      cases fetch p _ <;> rfl
  · rfl

theorem dispatch_relative (p : Code) (entry : Config) :
    dispatch (relative p) entry = dispatch p entry := by
  obtain ⟨ctl,w⟩ := entry
  cases ctl with
  | stop => rfl
  | run s =>
    simp only [dispatch,fetch_relative]
    cases fetch p (point s) with
    | none => rfl
    | some i =>
      simp only [Option.map_some]
      cases h : i.action <;> simp only [execute,unlocated,h,terminalExit,blame_relative] <;> rfl

def Image.key (p : Image) := {p with code := relative p.code}

theorem relocate {p q : Image} (same : p.key = q.key) (h : Execution p.code entry e) :
    Execution q.code entry e := by
  apply h.transport
  intro i _
  have eq : relative p.code = relative q.code := congrArg Image.code same
  rw [← dispatch_relative q.code,← eq,dispatch_relative]

theorem Callee.relocate (c : Callee) (same : p.key = q.key) (v : c.Verified p) : c.Verified q := by
  have leaves := congrArg Image.leaves same
  change p.leaves = q.leaves at leaves
  cases c with
  | absent => exact leaves.symm.trans v
  | linked j l t i =>
    refine ⟨leaves.symm.trans v.1,?_⟩
    intro x y hx hy
    obtain ⟨yes,no,run⟩ := v.2 x y hx hy
    exact ⟨yes,no,fun e a => Immutable.relocate same (run e a)⟩

theorem Spec.Adequate.relocate {c : Spec} (h : c.Adequate req s p) (same : p.key = q.key) :
    c.Adequate req s q := by
  have sig := congrArg Image.main same
  change p.main = q.main at sig
  obtain ⟨a,ok,leaf⟩ := h.signature
  have change {xs} (ret : Returns s p xs) : Returns s q xs := by
    obtain ⟨n,done,post⟩ := ret
    exact ⟨n,Immutable.relocate same done,post⟩
  refine ⟨⟨a,?_,a.relocate same leaf⟩,fun xs ty safe => change (h.point xs ty safe),
    h.admitted.1,change h.admitted.2⟩
  unfold matchesRequest
  rw [← sig]
  exact ok

theorem Total.Adequate.relocate (h : Adequate req p) (same : p.key = q.key) :
    Adequate req q := by
  have sig := congrArg Image.main same
  change p.main = q.main at sig
  obtain ⟨name,a,selected,verified⟩ := h.selected
  have all : ∀ xs, eligible q xs → ∃ n, returns q xs n := by
    intro xs fits
    unfold eligible at fits
    rw [← sig] at fits
    obtain ⟨n,done⟩ := h.all xs fits
    exact ⟨n,Immutable.relocate same done⟩
  have witness : eligible q req.witness := by
    unfold eligible
    rw [← sig]
    exact h.admitted.1
  exact ⟨⟨by rw [← sig]; exact name,a,selected,a.relocate same verified⟩,all,witness,all _ witness⟩

structure Change (p q : Image) (k : Site) : Prop where
  signature : q.main = p.main
  helpers : q.leaves = p.leaves
  different : p.code ≠ q.code
  code : q.code = rewrite p.code [k]

theorem batch_change (old : decode src = some p) (new : decode dst = some q)
    (main : q.main = p.main) (leaves : q.leaves = p.leaves)
    (ok : Batch.validate [row] src dst = true) :
    Change p q row.site ∧ ∃ a, V31.decode src = some a ∧ Batch.Exact a [row] src dst := by
  obtain ⟨a,da,db,exact⟩ := Batch.validated ok
  obtain ⟨m,d,_,eq⟩ := decoded old
  obtain ⟨m',d',_,eq'⟩ := decoded new
  rw [V31.decode,d,Option.map_some] at da
  cases da
  rw [V31.decode,d',Option.map_some] at db
  have code := congrArg V31.Image.code (Option.some.inj db)
  change m'.image.code = rewrite m.image.code [row.site] at code
  refine ⟨⟨main,leaves,?_,by rw [eq,eq',code]⟩,m.image,by rw [V31.decode,d]; rfl,exact⟩
  obtain ⟨_,i,_,hit,coords,_⟩ := exact.located row (.head _)
  have action := coords.2.2.2.2.2.2.1
  rw [eq,eq',code]
  intro same
  have h := fetch_rewrite m.image.code [row.site] row.site
  rw [← same,hit,Option.map_some] at h
  have bad := congrArg Instruction.action (Option.some.inj h)
  simp [select,promote,action] at bad

theorem Change.preserve (h : Change p q k) (run : returns p xs n) :
    returns q xs n ∧ Safe p.code [k] (start xs) ∧ Equivalent p.code q.code (start xs) := by
  have safe := Execution.safe run [k]
  have eq : Equivalent p.code q.code (start xs) := by rw [h.code]; exact safe.fixed.1
  exact ⟨Execution.transport run eq.packets,safe,eq⟩

end Immutable
end Oath.BIR.Generic
