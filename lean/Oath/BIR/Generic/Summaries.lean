import Oath.BIR.Generic.Calls

/- Compare a finite, typed execution of the linked machine with the
   read-only projection. A nested call contributes its own concrete
   execution and return, never a postulated result or a termination
   assumption. The projection forgets the result except for its type. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Reachable.append (left : Reachable p i j) (right : Reachable p j k) : Reachable p i k := by
  induction right with
  | start => exact left
  | step _ next ih => exact .step ih next

namespace V31

theorem fetch_summary (p : Code) (known : Summaries) (k : Site) :
    fetch (summarize p known) k = (fetch p k).map (resolveCall known) := by
  induction p with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨j,i⟩ := row
    by_cases h : k = j
    · subst j; simp [fetch,summarize,List.lookup]
    · simpa [fetch,summarize,List.lookup,beq_eq_false_iff_ne.mpr h] using ih

theorem body_fetch {b : Body} (here : fetch b.code k = some i) (known : Summaries) :
    (k,i) ∈ b.code ∧ fetch (b.resolved known) k = some (resolveCall known i) := by
  constructor
  · obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp here
    rw [eq]
    exact List.mem_append_right left (.head _)
  · rw [Body.resolved,fetch_summary,here]; rfl

def internal : Action → Bool
  | .direct .. | .trap .. => false
  | _ => true

theorem internal_step (hit : fetch p (point s) = some i)
    (here : fetch q (point s) = some (resolveCall known i)) (op : internal i.action)
    (next : Step (dispatch p) (.run s,w) j) : Step (dispatch q) (.run s,w) j := by
  have same : dispatch q (.run s,w) = dispatch p (.run s,w) := by
    simp only [dispatch,hit,here]
    cases h : i.action <;> rw [h] at op <;> try contradiction
    all_goals simp only [resolveCall,h,execute]; rfl
  unfold Step
  rw [same]
  exact next

-- A well-bracketed prefix is indexed by the actual endpoint. The call
-- constructor uses the machine's return step, with unconstrained target
-- frame and world. Their values follow from verification below.
inductive Concrete (p : Code) :
    Body → Values → List (Saved Datum) → World → State → World → Prop where
  | start {b : Body} {args saved w} :
      Concrete p b args saved w ⟨b.id,⟨0,0,args⟩,saved⟩ {w with memory := w.memory.enter}
  | localStep {s u i t z} (prior : Concrete p b args saved w s u)
      (row : fetch b.code (point s) = some i) (hit : fetch p (point s) = some i)
      (op : internal i.action) (operands : interior s u.memory i.action)
      (next : Step (dispatch p) (.run s,u) (.run t,z)) :
      Concrete p b args saved w t z
  | call {s u i t z} {f : Body} {dst width bindings bytes fresh inner typed child y ret r v}
      (prior : Concrete p b args saved w s u)
      (row : fetch b.code (point s) = some i) (hit : fetch p (point s) = some i)
      (op : i.action = .direct dst width f.id bindings bytes)
      (bound : bindArgs s bindings = some fresh)
      (verified : f.Verified inner bindings.length typed) (input : typed fresh)
      (nested : Concrete p f fresh (⟨s.id,s.frame,dst⟩::s.saved) u child y)
      (lastRow : fetch f.code (point child) = some ret) (lastHit : fetch p (point child) = some ret)
      (last : ret.action = .ret r) (result : child.frame.get (.reg r) = some v)
      (fits : Packets.result width v = v)
      (resume : Step (dispatch p) (.run child,y) (.run t,z)) :
      Concrete p b args saved w t z

theorem Concrete.reachable (run : Concrete p b args saved w t z) :
    Reachable p (invocation b.id args saved w) (.run t,z) := by
  induction run with
  | start => exact .start
  | localStep _ _ _ _ _ next ih => exact .step ih next
  | call _ _ hit op bound _ _ _ _ _ _ _ _ resume ih child =>
    exact .step ((Reachable.step ih ((call_step hit op bound _ _).mpr rfl)).append child) resume

theorem summary_return {b : Body} {bindings : List Binding} {parent : Summaries}
    (verified : b.Verified known bindings.length typed) (input : typed args)
    (op : i.action = .direct dst width b.id bindings bytes)
    (found : parent.lookup b.id = some bindings.length)
    (atCall : fetch q (point s) = some (resolveCall parent i))
    (run : b.Prefix known args (⟨s.id,s.frame,dst⟩::s.saved) w child u)
    (row : fetch b.code (point child) = some ret) (hit : fetch p (point child) = some ret)
    (last : ret.action = .ret r) (result : child.frame.get (.reg r) = some v)
    (fits : Packets.result width v = v) :
    let next := (Saved.mk s.id s.frame dst).resume s.saved v
    (∀ j, Step (dispatch p) (.run child,u) j ↔ j = (.run next,w)) ∧
      Step (dispatch q) (.run s,w) (.run next,w) ∧
      ∀ x, x ≠ .reg dst → next.frame.get x = s.frame.get x := by
  have endAt := (body_fetch row known).2
  simp only [resolveCall,last] at endAt
  obtain ⟨_,step,frame⟩ := verified_return verified input op found atCall run endAt last result fits
  obtain ⟨_,_,stack,world⟩ := verified.prefix_frame input run
  subst u
  exact ⟨return_step hit last result stack _,step,frame⟩

theorem Concrete.project (run : Concrete p b args saved w t z)
    (verified : b.Verified known n typed) (input : typed args) :
    b.Prefix known args saved w t z := by
  induction run generalizing known n typed with
  | start => exact .start
  | localStep _ row hit op operands next ih =>
    obtain ⟨mem,here⟩ := body_fetch row known
    exact .step (ih verified input) mem here operands (internal_step hit here op next)
  | call _ row _ op bound v live _ lastRow lastHit last result fits resume ih child =>
    obtain ⟨mem,here⟩ := body_fetch row known
    have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified.closed).2 _ mem
    simp only [supported,op] at valid
    obtain ⟨actual,abstract,_⟩ := summary_return v live op (of_decide_eq_true valid) here
      (child v live) lastRow lastHit last result fits
    rw [← (actual _).mp resume] at abstract
    exact .step (ih verified input) mem here (by rw [op]; exact ⟨_,bound⟩) abstract

theorem concrete_return {b : Body} {bindings : List Binding} {parent : Summaries}
    (verified : b.Verified known bindings.length typed) (input : typed args)
    (hit : fetch p (point s) = some i) (op : i.action = .direct dst width b.id bindings bytes)
    (bound : bindArgs s bindings = some args)
    (found : parent.lookup b.id = some bindings.length)
    (run : Concrete p b args (⟨s.id,s.frame,dst⟩::s.saved) w child u)
    (row : fetch b.code (point child) = some ret) (endAt : fetch p (point child) = some ret)
    (last : ret.action = .ret r) (result : child.frame.get (.reg r) = some v)
    (fits : Packets.result width v = v) :
    let next := (Saved.mk s.id s.frame dst).resume s.saved v
    Reachable p (.run s,w) (.run next,w) ∧
      Step (dispatch (summarize p parent)) (.run s,w) (.run next,w) ∧
      ∀ x, x ≠ .reg dst → next.frame.get x = s.frame.get x := by
  have here : fetch (summarize p parent) (point s) = some (resolveCall parent i) := by
    rw [fetch_summary,hit]; rfl
  obtain ⟨actual,abstract,frame⟩ := summary_return verified input op found here
    (run.project verified input) row endAt last result fits
  have push := (call_step hit op bound w _).mpr rfl
  exact ⟨.step ((Reachable.step .start push).append run.reachable) ((actual _).mpr rfl),abstract,frame⟩

theorem result_typed {ty : Input} (ok : ty.accepts v) : Packets.result (resultWidth ty) v = v := by
  cases ty with
  | fields | slice => rfl
  | leaf l =>
    cases l with
    | text => rfl
    | word width =>
      cases v <;> try contradiction
      case word n =>
        have small : n < 2^width := of_decide_eq_true ok
        by_cases unit : width = 0
        · rw [unit]; rfl
        · change (if width = 0 then Datum.word n else .word (n % 2^width)) = .word n
          rw [ite_eq_right unit,Nat.mod_eq_of_lt small]

-- Use just the two constructive equality laws for natural keys.
local instance : ReflBEq Nat where
  rfl := Nat.beq_refl _
local instance : LawfulBEq Nat where
  eq_of_beq := Nat.eq_of_beq_eq_true

theorem closed_return {m : Module} {bindings : List Binding} {typed : Values → Prop}
    (hit : fetch m.image.code (point s) = some i) (op : i.action = .direct dst width g bindings bytes)
    (bound : bindArgs s bindings = some args) (input : typed args)
    (found : (closeCalls m.eligible m.eligible.length).lookup g = some bindings.length) (w : World) :
    ∃ b ∈ m.eligible, b.id = g ∧ b.Verified (closeCalls m.eligible (m.eligible.length-1)) bindings.length typed ∧
      ∀ child u ret r v,
        Concrete m.image.code b args (⟨s.id,s.frame,dst⟩::s.saved) w child u →
        fetch b.code (point child) = some ret → fetch m.image.code (point child) = some ret →
        ret.action = .ret r → child.frame.get (.reg r) = some v → Packets.result width v = v →
        let next := (Saved.mk s.id s.frame dst).resume s.saved v
        Reachable m.image.code (.run s,w) (.run next,w) ∧
        Step (dispatch m.summaryCode) (.run s,w) (.run next,w) ∧
        ∀ x, x ≠ .reg dst → next.frame.get x = s.frame.get x := by
  have mem : (g,bindings.length) ∈ closeCalls m.eligible m.eligible.length := by
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp found
    rw [eq]
    exact List.mem_append_right left (.head _)
  cases fuel : m.eligible.length with
  | zero => rw [fuel] at mem; contradiction
  | succ n =>
    rw [fuel] at mem
    obtain ⟨b,included,rfl,verified⟩ := verified_layer mem typed
    refine ⟨b,included,rfl,verified,?_⟩
    intro child u ret r v run row endAt last result fits
    exact concrete_return verified input hit op bound found run row endAt last result fits

end V31
end Oath.BIR.Generic
