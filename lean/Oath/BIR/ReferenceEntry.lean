import Oath.BIR.ReferenceDomain
import Oath.BIR.Visits

/- Recover the actual path to a rejected entry. A normal execution of an
   arithmetic operation or a checked access would already have crossed a
   symbolic guard. `Front.refuses` stops at that guard. This is stronger
   than observing a denial somewhere in a completed execution. -/
namespace Oath.BIR.Reference

private def quiet : Instr → Prop
  | .binary _ _ op .. => match op with
    | .add | .sub | .mul | .div | .rem => False
    | _ => True
  | .memory (.load ..) | .memory (.store ..) | .access .. => False
  | _ => True

private theorem unguarded (h : calculate t a b op = some (v,none)) :
    quiet (.binary d t op inf i j o) := by
  cases op <;> try trivial
  all_goals simp only [calculate] at h
  all_goals repeat' split at h
  all_goals cases h

private inductive Rejects (p : Program) : State → Prop where
  | endAt {s : State} {o : Origin} : s.saved = [] →
      s.frame.fetch p s.id = some (.trap .requiresClause o) → Rejects p s
  | next {s t : State} {i : Instr} : s.frame.fetch p s.id = some i → quiet i →
      step p .frozen 0 s = .more t → Rejects p t → Rejects p s

private theorem Rejects.away (h : Rejects p s) (c : Opt.Change p q j e) : ¬ j.Active s := by
  intro hit
  have f := (c.fetch s.frame s.id).1 hit
  cases h with
  | endAt _ trap =>
    have bad := trap.symm.trans f.1
    cases e <;> cases bad
  | next pc silent =>
    rw [f.1] at pc
    cases pc
    cases e with
    | binary _ _ op => cases op <;> contradiction
    | _ => contradiction

private theorem Rejects.same (h : Rejects p s) (c : Opt.Change p q j e) :
    step q .frozen 0 s = step p .frozen 0 s := by
  simp only [step,(c.fetch s.frame s.id).2 (h.away c)]

private theorem Rejects.outcome (h : Rejects p s) (c : Opt.Change p q j e) :
    ∃ o, Finishes (step p .frozen 0) s (.trap .requiresClause o) ∧
      Finishes (step q .frozen 0) s (.trap .requiresClause o) := by
  induction h with
  | @endAt s o empty trap =>
    have last : step p .frozen 0 s = .stop (.trap .requiresClause o) := by rw [step,trap]; rfl
    exact ⟨o,.stop last,.stop (((endAt empty trap).same c).trans last)⟩
  | next pc silent move tail ih =>
    obtain ⟨o,a,b⟩ := ih
    exact ⟨o,.more move a,.more (((next pc silent move tail).same c).trans move) b⟩

private theorem Rejects.tail (h : Rejects p s) (move : step p .frozen 0 s = .more t) :
    Rejects p t := by
  cases h with
  | endAt _ trap => rw [step,trap] at move; contradiction
  | next _ _ step tail => rw [step] at move; cases move; exact tail

private theorem Rejects.never (h : Rejects p s) (c : Opt.Change p q j e)
    (reach : Reaches (step p .frozen 0) s t ∨ Reaches (step q .frozen 0) s t) :
    ¬ j.Active t := by
  have old : Rejects p t := by
    rcases reach with path | path
    · induction path with
      | start => exact h
      | more _ step ih => exact ih.tail step
    · induction path with
      | start => exact h
      | more _ step ih => exact ih.tail ((ih.same c).symm.trans step)
  exact old.away c

namespace Front

private theorem choose (c : Test) (t f : Tree) (b : Bool) :
    (tree (if b then .branch c t f else .choose c t f)).refuses x =
      if c.eval x then (tree t).refuses x else (tree f).refuses x := by
  cases b
  case true => rfl
  cases c <;> first | rfl | (rename_i b; cases b <;> rfl)

private theorem scalar (h : explore p .contract cut fuel s = some t)
    (a : Agrees x emptyValues s f) (denial : (tree t).refuses x = true) :
    Rejects p (.top f) := by
  induction fuel generalizing s f t with
  | zero => contradiction
  | succ fuel ih =>
    rw [explore] at h
    obtain ⟨ins,fetch,rest⟩ := Option.bind_eq_some_iff.mp h
    have pc : f.fetch p = some ins := by simpa only [Frame.fetch,a.pc,a.block] using fetch
    cases ins with
    | tuple | project | call | access | memory => contradiction
    | const d ty n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .next pc trivial ?_ (ih r (a.write _ v none) denial)
      simp only [step,Stack.top,Stack.write,pc,lit_sound e]
    | copy d src take =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .next pc trivial ?_ (ih r (a.write d v _) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read e]
    | extend =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .next pc trivial ?_ (ih r (a.write _ v none) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read e]
    | trunc d src _ ty =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i u
      obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
      refine .next pc trivial ?_ (ih r (a.write _ (.num (.narrow ty.width u)) none) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read e,Cell.atState,Expr.atState]
    | toSigned =>
      obtain ⟨v,_,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp r
      cases eq; contradiction
    | jump j =>
      have go : explore p .contract cut fuel (s.goto j) = some t := by
        cases cut with
        | none => exact rest
        | some edge =>
          dsimp only at rest
          split at rest
          · obtain ⟨_,rfl,_⟩ := Cut.finish_sound rest a; contradiction
          · exact rest
      refine .next pc trivial ?_ (ih go (a.goto j) denial)
      simp only [step,Stack.top,Stack.goto,pc]
    | ret =>
      obtain ⟨v,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> cases eq <;> contradiction
    | trap kind site =>
      cases rest
      cases kind <;> first | contradiction | exact .endAt rfl pc
    | branch i y n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i c
      obtain ⟨yes,ey,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨no,en,q⟩ := Option.bind_eq_some_iff.mp r
      cases q
      rw [choose] at denial
      unfold Test.eval at denial
      split at denial
      · refine .next pc trivial ?_ (ih ey (a.goto y) denial)
        simp only [step,Stack.top,pc,a.read e,Cell.atState,‹c.atState x emptyValues = true›]; rfl
      · refine .next pc trivial ?_ (ih en (a.goto n) denial)
        simp only [step,Stack.top,pc,a.read e,Cell.atState,
          Bool.eq_false_iff.mpr ‹c.atState x emptyValues ≠ true›]; rfl
    | binary d ty op inf i j site =>
      obtain ⟨va,ea,r⟩ := Option.bind_eq_some_iff.mp rest
      cases va <;> try contradiction
      obtain ⟨vb,eb,r⟩ := Option.bind_eq_some_iff.mp r
      cases vb <;> try contradiction
      obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨⟨v,c⟩,found,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨body,ebody,q⟩ := Option.bind_eq_some_iff.mp r
      cases q
      cases c <;> try contradiction
      refine .next pc (unguarded found) ?_ (ih ebody (a.write _ v none) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read ea,a.read eb,Cell.atState]
      exact calculate_sound found x emptyValues inf site (fun z => .more (.top (f.write (.reg d) z)))

private theorem fill (h : Structured.memory s op = some (d,v,none)) :
    quiet (.memory op) := by
  cases op with
  | fill => trivial
  | load | store =>
    obtain ⟨arr,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases arr <;> try contradiction
    obtain ⟨index,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases index <;> try contradiction
    first
    | obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h; cases e
    | obtain ⟨src,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases src <;> try contradiction
      obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
      cases e

private theorem structured (h : Structured.walk p .contract fuel s = some t)
    (a : Agrees x emptyValues s f) (denial : (path t).refuses x = true) :
    Rejects p (.top f) := by
  induction fuel generalizing s f t with
  | zero => contradiction
  | succ fuel ih =>
    rw [Structured.walk] at h
    obtain ⟨ins,fetch,rest⟩ := Option.bind_eq_some_iff.mp h
    have pc : f.fetch p = some ins := by simpa only [Frame.fetch,a.pc,a.block] using fetch
    cases ins with
    | tuple | project | call | access => contradiction
    | memory op =>
      obtain ⟨⟨d,v,c⟩,e,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨body,ebody,last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      cases c <;> try contradiction
      refine .next pc (fill e) ?_ (ih ebody (a.write _ v none) denial)
      simp only [step,Stack.top,pc]
      exact Structured.memory_sound e a rfl
    | const d ty n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .next pc trivial ?_ (ih r (a.write _ v none) denial)
      simp only [step,Stack.top,Stack.write,pc,lit_sound e]
    | copy d src take =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .next pc trivial ?_ (ih r (a.write d v _) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read e]
    | extend =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      refine .next pc trivial ?_ (ih r (a.write _ v none) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read e]
    | trunc d src _ ty =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i u
      obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
      refine .next pc trivial ?_ (ih r (a.write _ (.num (.narrow ty.width u)) none) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read e,Cell.atState,Expr.atState]
    | toSigned =>
      obtain ⟨v,_,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp r
      cases eq; contradiction
    | jump j =>
      dsimp only at rest
      split at rest
      · refine .next pc trivial ?_ (ih rest (a.goto j) denial)
        simp only [step,Stack.top,Stack.goto,pc]
      · obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp rest
        split at tail <;> obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp tail <;>
          cases last <;> contradiction
    | ret =>
      obtain ⟨v,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> cases eq <;> contradiction
    | trap kind site =>
      cases rest
      cases kind <;> first | contradiction | exact .endAt rfl pc
    | branch i y n =>
      obtain ⟨v,e,r⟩ := Option.bind_eq_some_iff.mp rest
      cases v <;> try contradiction
      rename_i c
      obtain ⟨yes,ey,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨no,en,q⟩ := Option.bind_eq_some_iff.mp r
      cases q
      change (if c.atState x emptyValues then _ else _) = true at denial
      split at denial
      · refine .next pc trivial ?_ (ih ey (a.goto y) denial)
        simp only [step,Stack.top,pc,a.read e,Cell.atState,‹c.atState x emptyValues = true›]; rfl
      · refine .next pc trivial ?_ (ih en (a.goto n) denial)
        simp only [step,Stack.top,pc,a.read e,Cell.atState,
          Bool.eq_false_iff.mpr ‹c.atState x emptyValues ≠ true›]; rfl
    | binary d ty op inf i j site =>
      obtain ⟨va,ea,r⟩ := Option.bind_eq_some_iff.mp rest
      cases va <;> try contradiction
      obtain ⟨vb,eb,r⟩ := Option.bind_eq_some_iff.mp r
      cases vb <;> try contradiction
      obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨⟨v,c⟩,found,r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨body,ebody,q⟩ := Option.bind_eq_some_iff.mp r
      cases q
      cases c <;> try contradiction
      refine .next pc (unguarded found) ?_ (ih ebody (a.write _ v none) denial)
      simp only [step,Stack.top,Stack.write,pc,a.read ea,a.read eb,Cell.atState]
      exact calculate_sound found x emptyValues inf site (fun z => .more (.top (f.write (.reg d) z)))

open Calls in
private theorem calling (h : walk p .contract r fuel leaves s = some t)
    (denial : (calls t).refuses x = true) : Rejects p (realize x [] s) := by
  induction fuel generalizing leaves s t with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at h
    obtain ⟨op,atPC,h⟩ := Option.bind_eq_some_iff.mp h
    have pc : (realize x [] s).frame.fetch p (realize x [] s).id = some op := atPC
    have get : ∀ {i v}, s.frame.get i = some v →
        (realize x [] s).frame.get i = some (eval x v) := fun e => Calls.read e
    cases op with
    | access | memory => contradiction
    | const =>
      obtain ⟨_,e,h⟩ := Option.bind_eq_some_iff.mp h
      refine .next pc trivial ?_ (ih h denial)
      simp only [step,pc,write,eval_cell,lit_sound e]
    | copy | extend =>
      obtain ⟨_,e,h⟩ := Option.bind_eq_some_iff.mp h
      refine .next pc trivial ?_ (ih h denial)
      simp only [step,pc,write,get e]
    | trunc =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      refine .next pc trivial ?_ (ih h denial)
      simp only [step,pc,write,get e,eval,Expr.atState]
    | toSigned =>
      obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp h
      cases q; contradiction
    | jump =>
      refine .next pc trivial ?_ (ih h denial)
      rw [step,pc]; rfl
    | branch =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      rename_i c
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨yes,ey,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨no,en,q⟩ := Option.bind_eq_some_iff.mp h
      cases q
      change (if c.eval x then _ else _) = true at denial
      split at denial
      · refine .next pc trivial ?_ (ih ey denial)
        simp only [step,pc,get e,eval,‹c.eval x = true›]; rfl
      · refine .next pc trivial ?_ (ih en denial)
        simp only [step,pc,get e,eval,Bool.eq_false_iff.mpr ‹c.eval x ≠ true›]; rfl
    | trap kind site =>
      change some (if Mode.contract = .contract ∧ kind = .requiresClause ∧ r.inner = false ∧ s.saved = []
        then Path.denied else .fault) = some t at h
      split at h
      · rename_i ok
        obtain ⟨_,rfl,_,empty⟩ := ok
        exact .endAt (by simp [realize,empty]) pc
      · cases h; contradiction
    | tuple =>
      obtain ⟨a,ea,h⟩ := Option.bind_eq_some_iff.mp h
      cases a <;> try contradiction
      obtain ⟨b,eb,h⟩ := Option.bind_eq_some_iff.mp h
      cases b <;> try contradiction
      refine .next pc trivial ?_ (ih h denial)
      simp only [step,pc,get ea,get eb,write,eval]
    | project _ _ high =>
      obtain ⟨a,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases a <;> try contradiction
      refine .next pc trivial ?_ (ih h denial)
      cases high <;> simp only [step,pc,get e,write,eval,Bool.false_eq_true,ite_true,ite_false]
    | ret =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases saved : s.saved with
      | nil =>
        rw [saved] at h
        cases v <;> simp only [finish] at h <;> try contradiction
        all_goals split at h <;> cases h <;> contradiction
      | cons f rest =>
        rw [saved] at h
        refine .next pc trivial ?_ (ih h denial)
        simp only [step,pc,get e,resume]
        simp only [realize,saved,List.map_cons,List.cons_append,leave]
    | binary d ty op inf i j site =>
      obtain ⟨a,ea,h⟩ := Option.bind_eq_some_iff.mp h
      cases a <;> try contradiction
      obtain ⟨b,eb,h⟩ := Option.bind_eq_some_iff.mp h
      cases b <;> try contradiction
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨v,c⟩,found,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨body,rest,q⟩ := Option.bind_eq_some_iff.mp h
      cases q
      cases c <;> try contradiction
      refine .next pc (unguarded found) ?_ (ih rest denial)
      rw [write,eval_cell]
      simp only [step,pc,get ea,get eb,eval]
      exact calculate_sound found x emptyValues inf site
        (fun v => .more ((realize x [] s).write (.reg d) v))
    | call d id i site =>
      obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases v <;> try contradiction
      by_cases hit : id = r.target
      · simp only [ite_eq_left hit] at h
        obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp h
        cases q; contradiction
      · simp only [ite_eq_right hit] at h
        refine .next pc trivial ?_ (ih h denial)
        simp only [step,pc,get e,eval,enter]

private theorem entry (h : Computation.Matches p .contract t)
    (denial : (read t).refuses x = true) : Rejects p (start p x) := by
  cases t with
  | scalar =>
    obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp h
    exact scalar run (agrees_start p x) denial
  | loop =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,run,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact scalar run (agrees_start p x) denial
  | structured => exact structured h (agrees_start p x) denial
  | calls =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,run,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    rw [← Calls.initial_eq]
    exact calling run denial

end Front

def SameDenial (p q : Program) (j : Opt.Site) (x : Nat) :=
  let args := inputs x 0
  (∃ o, Completes p .frozen args (.trap .requiresClause o) ∧
        Completes q .frozen args (.trap .requiresClause o)) ∧
  ∀ s, (Reaches (step p .frozen 0) (start p args) s ∨
        Reaches (step q .frozen 0) (start q args) s) → ¬ j.Active s

theorem entry_denial (h : domain p d ty = true) (repr : x < 2^ty.bits)
    (out : d.inside x = false) (c : Opt.Change p q j e) : SameDenial p q j x := by
  unfold domain at h
  cases run : Computation.recover p .contract with
  | none => simp [run] at h
  | some t =>
    simp only [run,Option.any_some] at h
    have rejects := Front.entry (Computation.matched run) (Front.outside h repr out)
    obtain ⟨o,before,after⟩ := rejects.outcome c
    rw [← c.starts] at after
    exact ⟨⟨o,completes before,completes after⟩,fun s path =>
      rejects.never c (by rw [c.starts] at path; exact path)⟩

end Oath.BIR.Reference
