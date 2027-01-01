import Oath.BIR.Claims
import Oath.BIR.Generic.CallEdits
import Oath.BIR.Generic.ImmutableEdits

/- An excluded argument follows just the entry tests. Prove this on
   the original packets: a recognized denial cannot cross a guard,
   even a guard which would have succeeded at that particular input.
   The frozen run retains the origin of the failing requirement. -/
namespace Oath.BIR.Generic.Recursion
open Scalar
set_option backward.match.sparseCases false

def Quiet (a : Action) := ∀ c b, a ≠ .guard c b

def Rejects (p : Code) (entry : Config) :=
  (∃ o, Execution p entry (.trap 4 o)) ∧
  ∀ s w, Reachable p entry (.run s,w) → ∀ i, fetch p (point s) = some i → Quiet i.action

private theorem prepend (hit : fetch p (point s) = some i) (quiet : Quiet i.action) (w : World)
    (move : execute p w.mode s w.memory i = .tick c m)
    (tail : Rejects p (c,{w with memory := m})) : Rejects p (.run s,w) := by
  obtain ⟨⟨o,fin⟩,away⟩ := tail
  refine ⟨⟨o,.prepend hit w move fin⟩,?_⟩
  have suffix {j} (seen : Reachable p (.run s,w) j) :
      j = (.run s,w) ∨ Reachable p (c,{w with memory := m}) j := by
    induction seen with
    | start => exact .inl rfl
    | step _ tick ih =>
      right
      rcases ih with rfl | rest
      · rw [(tick_iff hit w move).mp tick]; exact .start
      · exact .step rest tick
  intro u v seen inst row
  rcases suffix seen with eq | rest
  · cases eq; cases Option.some.inj (hit.symm.trans row); exact quiet
  · exact away _ _ rest _ row

private theorem last (hit : fetch p (point s) = some i) (quiet : Quiet i.action) (w : World)
    (move : execute p w.mode s w.memory i = finish s w.memory (.trap 4 o)) :
    Rejects p (.run s,w) := by
  apply prepend hit quiet w move
  refine ⟨⟨o,.done⟩,?_⟩
  intro u v seen
  have fixed {j z} (r : Reachable p (.stop s (.trap 4 o),z) j) : j = (.stop s (.trap 4 o),z) := by
    induction r with
    | start => rfl
    | step _ tick ih => cases ih; obtain ⟨a,_⟩ := tick; exact nomatch a
  cases fixed seen

private theorem plain (h : (binary t a b op).2 = none) :
    Quiet (Legacy.action d t inf i j op) := by
  intro c m eq
  cases op <;> first | contradiction | cases eq

private theorem scalar_step {s : Scalar.Store}
    (row : Scalar.step p l s = some (next,o))
    (hit : fetch p (position l s) = some i)
    (pass : ∀ u g, next ≠ .advance u (some g)) : Quiet i.action := by
  obtain ⟨_,read,more⟩ := Option.bind_eq_some_iff.mp row
  cases Option.some.inj (read.symm.trans hit)
  obtain ⟨op,_,eq⟩ := Option.bind_eq_some_iff.mp more
  split at eq
  · next same =>
    obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    rw [← same]
    cases op with
    | binary d t inf i j op =>
      simp only [Scalar.applyOp] at run
      split at run
      · contradiction
      obtain ⟨a,_,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨b,_,run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      cases g : (binary t a b op).2 with
      | none => exact plain g
      | some v => rw [g] at pass; exact False.elim (pass _ _ rfl)
    | literal _ _ src => cases src <;> intro c b bad <;> cases bad
    | _ => intro c b bad; cases bad
  · contradiction

theorem scalar_entry {w : World} (mode : w.mode = .frozen)
    (ok : Scalar.walk p l depth budget s = some (t,left))
    (h : Scalar.Valid (Bounded.inputs x) s)
    (deny : (Prefix.read Endpoint.scalar t).refuses x = true) :
    Rejects p (.run (state l (Bounded.inputs x) s),w) := by
  induction depth generalizing budget s t left with
  | zero => contradiction
  | succ depth ih =>
    cases budget with
    | zero => contradiction
    | succ budget =>
      obtain ⟨⟨next,o⟩,row,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨i,hit,law⟩ := Scalar.step_sound row h w
      have quiet := scalar_step row hit
      cases next with
      | advance u g =>
        obtain ⟨⟨tail,n⟩,more,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        cases g with
        | some => contradiction
        | none =>
          obtain ⟨valid,move⟩ := law rfl
          exact prepend hit (quiet (by intros; nofun)) w move (ih more valid deny)
      | fork c y n =>
        obtain ⟨⟨yes,b⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨⟨no,r⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        obtain ⟨flag,test,inside⟩ := Prefix.branch_refuses deny
        simp only [Scalar.Next.Sound,Endpoint.scalar_eval test] at law
        apply prepend hit (quiet (by intros; nofun)) w law
        cases flag
        · exact ih second h inside
        · exact ih first h inside
      | returned => cases eq; contradiction
      | trap k =>
        cases eq
        have req : k = 4 := by
          have stop := Prefix.scalar deny
          rw [Scalar.observe] at stop
          split at stop
          · next yes => exact yes.2.2
          · contradiction
        subst k
        simp only [Scalar.Next.Sound,mode] at law
        exact last (o := o) hit (quiet (by intros; nofun)) w (by rw [mode]; exact law)

private theorem loop_step (row : Loops.step p l f = some (next,o))
    (hit : fetch p (Loops.site l f) = some i)
    (pass : ∀ u g, next ≠ .advance u (some g)) : Quiet i.action := by
  obtain ⟨_,read,more⟩ := Option.bind_eq_some_iff.mp row
  cases Option.some.inj (read.symm.trans hit)
  obtain ⟨op,_,eq⟩ := Option.bind_eq_some_iff.mp more
  split at eq
  · next same =>
    obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    rw [← same]
    cases op with
    | load =>
      obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
      cases run; exact False.elim (pass _ _ rfl)
    | store =>
      obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
      cases run; exact False.elim (pass _ _ rfl)
    | scalar op =>
      cases op with
      | binary d t inf i j op =>
        simp only [Loops.applyOp,Loops.applyScalar] at run
        split at run
        · contradiction
        obtain ⟨a,_,run⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨b,_,run⟩ := Option.bind_eq_some_iff.mp run
        cases run
        cases g : (binary t (.input 0) b.rhs op).2 with
        | none => exact plain g
        | some v => simp only [Loops.emit,g,Option.map_some] at pass; exact False.elim (pass _ _ rfl)
      | literal _ _ src => cases src <;> intro c b bad <;> cases bad
      | _ => intro c b bad; cases bad
    | _ => intro c b bad; cases bad
  · contradiction

theorem loop_entry {w : World} (mode : w.mode = .frozen)
    (ok : Loops.walk p l cuts depth budget f = some (t,left))
    (h : Loops.Agrees l (Bounded.inputs x) emptyValues f u)
    (deny : (Prefix.read Endpoint.loop t).refuses x = true) :
    Rejects p (.run u,w) := by
  induction depth generalizing budget f u t left with
  | zero => contradiction
  | succ depth ih =>
    cases budget with
    | zero => contradiction
    | succ budget =>
      obtain ⟨⟨next,o⟩,row,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨i,hit,law⟩ := Loops.step_sound row h w
      have quiet := loop_step row (i := i) (by rw [← h.here]; exact hit)
      cases next with
      | advance v g =>
        obtain ⟨⟨tail,n⟩,more,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        cases g with
        | some => contradiction
        | none =>
          obtain ⟨_,valid,_,move⟩ := law rfl
          exact prepend hit (quiet (by intros; nofun)) w move (ih more valid deny)
      | fork c y n =>
        obtain ⟨⟨yes,b⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨⟨no,r⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        obtain ⟨flag,test,inside⟩ := Prefix.branch_refuses deny
        simp only [Loops.Next.Sound,Endpoint.loop_eval test] at law
        apply prepend hit (quiet (by intros; nofun)) w law
        cases flag
        · exact ih second (h.goto _) inside
        · exact ih first (h.goto _) inside
      | returned => cases eq; contradiction
      | trap k =>
        cases eq
        have req : k = 4 := by
          have stop := Prefix.loop deny
          rw [Loops.run,Loops.observe] at stop
          split at stop
          · next yes => exact yes.2.2
          · contradiction
        subst k
        simp only [Loops.Next.Sound,mode,terminalExit,h.top] at law
        exact last (o := o) hit (quiet (by intros; nofun)) w (by rw [mode]; exact law)
      | jump j =>
        dsimp only at eq
        split at eq
        · exact prepend hit (quiet (by intros; nofun)) w law (ih eq (h.goto j) deny)
        · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          split at eq
          · obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp eq
            cases eq; contradiction
          · split at eq <;> first | contradiction | (cases eq; contradiction)

private theorem call_step (row : step p ls s = some (next,o))
    (hit : fetch p (site s) = some i)
    (pass : ∀ u g, next ≠ .advance u (some g)) : Quiet i.action := by
  obtain ⟨_,read,more⟩ := Option.bind_eq_some_iff.mp row
  cases Option.some.inj (read.symm.trans hit)
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨op,_,eq⟩ := Option.bind_eq_some_iff.mp more
  split at eq
  · next same =>
    obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    rw [← same]
    cases op with
    | scalar op =>
      cases op with
      | binary d t inf i j op =>
        delta applyOp applyScalar at run
        dsimp only at run
        by_cases bad : (!allowed t op) = true
        · rw [ite_eq_left bad] at run; contradiction
        rw [ite_eq_right bad] at run
        obtain ⟨a,_,run⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨b,_,run⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
        cases run
        cases g : (binary t a b op).2 with
        | none => exact plain g
        | some v => rw [g] at pass; exact False.elim (pass _ _ rfl)
      | literal _ _ src => cases src <;> intro c b bad <;> cases bad
      | _ => intro c b bad; cases bad
    | _ => intro c b bad; cases bad
  · contradiction

theorem call_entry {w : World} (mode : w.mode = .frozen)
    (ok : walk p ls cut false ty depth budget s = some (t,left))
    (h : Valid (Bounded.inputs x) s)
    (deny : (Prefix.read Endpoint.scalar t).refuses x = true) :
    Rejects p (.run (realize (Bounded.inputs x) [] s),active w s) := by
  induction depth generalizing budget s t left with
  | zero => contradiction
  | succ depth ih =>
    cases budget with
    | zero => contradiction
    | succ budget =>
      obtain ⟨⟨next,o⟩,row,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨i,hit,law⟩ := step_sound row h [] w
      have quiet := call_step row hit
      cases next with
      | advance u g =>
        obtain ⟨⟨body,n⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        cases g with
        | some => contradiction
        | none =>
          obtain ⟨valid,scope,tick⟩ := law rfl
          have fin := ih rest valid deny
          rw [scope] at fin
          exact prepend hit (quiet (by intros; nofun)) (active w s) tick fin
      | fork c y n =>
        obtain ⟨⟨yes,b⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨⟨no,r⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        obtain ⟨flag,test,inside⟩ := Prefix.branch_refuses deny
        simp only [Next.Sound,Endpoint.scalar_eval test] at law
        apply prepend hit (quiet (by intros; nofun)) (active w s) law
        cases flag
        · exact ih second ⟨h.frame,h.saved⟩ inside
        · exact ih first ⟨h.frame,h.saved⟩ inside
      | trap k =>
        cases eq
        have req : k = 4 ∧ s.saved = [] := by
          have stop := Prefix.calls (pair := false) (more := fun _ => .fault) deny
          rw [observe] at stop
          split at stop
          · next yes => exact ⟨yes.2.2,List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp yes.2.1).2⟩
          · contradiction
        obtain ⟨rfl,empty⟩ := req
        have top : (realize (Bounded.inputs x) [] s).saved = [] := by simp [realize,empty]
        simp only [Next.Sound,mode,terminalExit,top] at law
        apply last (o := o) hit (quiet (by intros; nofun)) (active w s)
        change execute _ w.mode _ _ _ = _
        rw [mode]; exact law
      | ret v =>
        obtain ⟨valid,tick⟩ := law
        dsimp only at eq
        split at eq
        · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq; contradiction
        · next f rest saved =>
          obtain ⟨live,back⟩ := resumed h saved valid []
          have fin := ih eq live deny
          rw [back] at fin
          have restore : (realize (Bounded.inputs x) [] s).saved =
              mapSaved (Item.datum (Bounded.inputs x)) f :: (rest.map (mapSaved (Item.datum (Bounded.inputs x))) ++ []) := by
            simp only [realize,saved,List.map_cons,List.cons_append]
          rw [restore] at tick
          apply prepend hit (quiet (by intros; nofun)) (active w s) tick
          simp only [active,saved,List.length_cons,scopes]
          exact fin
      | direct d width g args =>
        dsimp only at eq
        split at eq
        · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq; contradiction
        · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨get,bound,rest⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨live,ready⟩ := bind_sound h bound []
          exact prepend hit (quiet (by intros; nofun)) (active w s) (law _ ready)
            (ih rest (pushed h live d g) deny)

theorem Side.rejected {a : Side} (link : Linked p name budget a) (one : p.frames.length = 1)
    (small : InBounds (a.signature.params.map Prod.snd) (Bounded.inputs x))
    (bad : a.prefixOf.refuses x = true) :
    Rejects p.image.code (Scalar.start a.signature (Bounded.inputs x) .frozen) := by
  let w : World := {memory := .empty,mode := .frozen}
  cases a with
  | scalar l t =>
    have ok := link.2
    unfold Scalar.reconstruct at ok
    rw [ite_eq_left (show p.frames.length ≤ 1 by rw [one]; decide)] at ok
    obtain ⟨⟨_,_⟩,run,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact scalar_entry (w := w) rfl run (Scalar.initial_valid small) bad
  | loop l t =>
    obtain ⟨⟨path,_⟩,steps,eq⟩ := Option.bind_eq_some_iff.mp link.2
    change (if Loops.complete l.cuts path then some path else none) = some t at eq
    split at eq
    · cases eq; exact loop_entry (w := w) rfl steps (Loops.initial_agrees small) bad
    · contradiction
  | calls l b =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp link.2
    obtain ⟨⟨_,_⟩,steps,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨live,eq⟩ := initial_valid (l := l.signature) small
    change Rejects _ (Scalar.start l.signature _ _)
    rw [Scalar.start,← eq]
    exact call_entry (w := w) rfl steps live bad

end Oath.BIR.Generic.Recursion
