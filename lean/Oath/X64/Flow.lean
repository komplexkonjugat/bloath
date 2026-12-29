import Oath.X64.Total

/- Local obligations for loops and recursion. A proof can stop at a
   labelled cut with a preserved invariant instead of unrolling the next
   iteration or assuming termination. Only instructions between two
   cuts, or between the last cut and RET, count against the rank. -/
namespace Oath.X64.Structural
open Oath.BIR.Generic (Config Site)
open Oath.Ground (Path)
set_option backward.match.sparseCases false

inductive Segment (e : Image) (bound : Nat) (inv : Site → Cursor → Prop) : Cursor → Prop
  | arrive (atCut : e.site c.machine.core.pc = some k) (start : inv k c) : Segment e bound inv c
  | halt (le : c.left ≤ bound) (exit : finish e c.frames c.machine c.source = some r) :
      Segment e bound inv c
  | more (le : c.left ≤ bound) (silent : e.site c.machine.core.pc = none)
      (step : e.Edge bound c d) (tail : Segment e bound inv d) : Segment e bound inv c

variable {e : Image} {bound : Nat} {c : Cursor} {m out : Machine} {i j : Config}

theorem blocks {inv : Site → Cursor → Prop} (entry : Segment e bound inv c)
    (row : ∀ k x, e.site x.machine.core.pc = some k → inv k x →
      x.left ≤ bound ∧ ∃ y, e.Edge bound x y ∧ Segment e bound inv y) :
    e.Safe bound c := by
  apply invariant (inv := Segment e bound inv) entry
  · intro x hx
    cases hx with
    | arrive atCut start =>
      obtain ⟨le,y,step,_⟩ := row _ _ atCut start
      exact ⟨le,.inr ⟨y,step⟩⟩
    | halt le exit => exact ⟨le,.inl ⟨_,exit⟩⟩
    | more le _ step _ => exact ⟨le,.inr ⟨_,step⟩⟩
  · intro x y hx edge
    cases hx with
    | arrive atCut start =>
      obtain ⟨_,_,step,tail⟩ := row _ _ atCut start
      cases Option.some.inj (step.symm.trans edge)
      exact tail
    | halt _ exit =>
      obtain ⟨eq,h⟩ := finished exit
      obtain ⟨_,live,_⟩ := (transition edge).1.1
      exact False.elim (live (by rw [← eq]; exact h.pc))
    | more _ _ step tail =>
      cases Option.some.inj (step.symm.trans edge)
      exact tail

theorem control (rel : e.related bound m i) (move : e.Step m out) :
    (∃ l ∈ e.code.lines, l.pc = m.core.pc ∧ m.core.mem.fetch m.core.pc = some l.inst) ∧
    ((e.site m.core.pc = none ∧ e.related bound out i ∧
      e.distance bound out < e.distance bound m) ∨
      ∃ k xs j, e.site m.core.pc = some k ∧ cut e m xs i k = true ∧
        sourceStep e.program i = some j ∧ e.related bound out j) := by
  obtain ⟨c,safe,rfl,rfl⟩ := rel
  obtain ⟨d,edge,after,rfl,_⟩ := simulate safe move
  obtain ⟨_,_,stack,change⟩ := transition edge
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp stack
  obtain ⟨fetch,l,mem,pc,rfl⟩ := current_line read
  refine ⟨⟨l,mem,pc,fetch⟩,?_⟩
  rcases change with ⟨no,same,_⟩ | ⟨k,yes,atCut,_,_,src⟩
  · exact .inl ⟨no,⟨d,after,rfl,same⟩,rank_drop safe edge no⟩
  · exact .inr ⟨k,_,_,yes,atCut,src,d,after,rfl,rfl⟩

-- Each enabled source transition is taken after finitely many silent
-- instructions. This direction includes the actual cut and its frame.
theorem forward_step (rel : e.related bound m i) (src : Source e.program i j) :
    ∃ n k xs t u, Path e.Step m n t ∧ e.site t.core.pc = some k ∧
      cut e t xs i k = true ∧ e.Step t u ∧ e.related bound u j := by
  suffices ∀ z m, e.related bound m i → e.distance bound m < z →
      ∃ n k xs t u, Path e.Step m n t ∧ e.site t.core.pc = some k ∧
        cut e t xs i k = true ∧ e.Step t u ∧ e.related bound u j from
    this _ _ rel (Nat.lt_succ_self _)
  clear rel
  intro z
  induction z with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ z ih =>
    intro x h lt
    have live : x.core.pc ≠ e.stop := by
      intro stop
      obtain ⟨_,exit,_⟩ := stopped h stop
      exact terminal exit.source src
    obtain ⟨y,step⟩ : ∃ y, e.Step x y := by
      obtain ⟨c,safe,rfl,_⟩ := h
      obtain ⟨_,edge⟩ := enabled safe live
      exact (transition edge).1.1
    rcases (control h step).2 with ⟨_,stay,drop⟩ | ⟨k,xs,v,pc,matchAt,tickEq,next⟩
    · obtain ⟨_,k,xs,t,u,path,rest⟩ := ih y stay (Nat.lt_of_lt_of_le drop (Nat.le_of_lt_succ lt))
      exact ⟨_,k,xs,t,u,Ground.join (.more .nil step) path,rest⟩
    · have eq := (tick tickEq).2 j src
      exact ⟨0,k,xs,x,y,.nil,pc,matchAt,step,eq.symm ▸ next⟩

theorem forward (rel : e.related bound m i) (run : Path (Source e.program) i n j) :
    ∃ k out, n ≤ k ∧ Path e.Step m k out ∧ e.related bound out j := by
  induction run with
  | nil => exact ⟨0,m,Nat.le_refl _,.nil,rel⟩
  | more _ src ih =>
    obtain ⟨_,_,le,path,r⟩ := ih
    obtain ⟨_,_,_,_,u,pre,_,_,step,next⟩ := forward_step r src
    exact ⟨_,u,Nat.succ_le_succ (Nat.le_add_right_of_le le),.more (Ground.join path pre) step,next⟩

-- Compute the witness from the site and dispatch. Extracting it from
-- an existential proof would need a choice principle.
def Image.matcher (e : Image) (bound : Nat) :
    Ground.Matcher e.Step (Source e.program) (e.link bound).rel (e.link bound).rank := by
  intro x y i h step
  have hit := (control (bound := bound) (i := i) h step).2
  cases atPC : e.site x.core.pc with
  | none =>
    refine ⟨i,.nil,?_⟩
    rcases hit with ⟨_,rel,drop⟩|⟨_,_,_,bad,_⟩
    · exact ⟨rel,fun _ => drop⟩
    · rw [atPC] at bad; contradiction
  | some k =>
    have result : ∃ j, sourceStep e.program i = some j ∧ e.related bound y j := by
      rcases hit with ⟨bad,_⟩|⟨_,_,j,_,_,src,rel⟩
      · rw [atPC] at bad; contradiction
      · exact ⟨j,src,rel⟩
    cases read : sourceStep e.program i with
    | none =>
      exact False.elim (by obtain ⟨_,eq,_⟩ := result; rw [read] at eq; contradiction)
    | some j =>
      have src : Source e.program i j := by
        obtain ⟨v,edge⟩ := (tick read).1
        exact (tick read).2 v edge ▸ edge
      refine ⟨j,.more .nil src,?_,fun z => False.elim (Nat.succ_ne_zero _ z)⟩
      obtain ⟨_,eq,rel⟩ := result
      cases Option.some.inj (read.symm.trans eq)
      exact rel

-- An infinite execution has no external replies in this fragment.
-- Every visited BIR site agrees with the same cofinal source run.
theorem infinite (run : Nat → Machine) (start : e.related bound (run 0) i)
    (steps : ∀ n, e.Step (run n) (run (n+1))) :
    ∃ (src : Nat → Config) (index : Nat → Nat), src 0 = i ∧
      (∀ k, Source e.program (src k) (src (k+1))) ∧
      (∀ k, ∃ n, k ≤ index n) ∧ (∀ n, index n ≤ index (n+1)) ∧
      ∀ n, e.related bound (run n) (src (index n)) ∧
        ∀ k, e.site (run n).core.pc = some k → ∃ xs, cut e (run n) xs (src (index n)) k = true := by
  obtain ⟨src,index,init,edges,corr⟩ := Ground.forever (e.link bound) (e.matcher bound)
    (fun _ => ([] : List Unit)) (fun _ => []) (fun _ => rfl) run (s := i) start steps
  refine ⟨src,index,init,edges,corr.cofinal,corr.mono,fun n => ⟨corr.related n,?_⟩⟩
  intro k pc
  rcases (control (bound := bound) (i := src (index n)) (corr.related n) (steps n)).2 with
    ⟨bad,_⟩ | ⟨_,xs,_,atSite,h,_⟩
  · rw [pc] at bad; contradiction
  · cases Option.some.inj (pc.symm.trans atSite); exact ⟨xs,h⟩

end Oath.X64.Structural
