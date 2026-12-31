import Oath.Source.Compose.Simulation

namespace Oath.Source.Compose.Indexed
open Aggregate
open Control (world tick)
open BIR.Generic (World fetch execute finish terminalExit enter)
set_option backward.match.sparseCases false

variable {q : Layout} {w : World} {fn : Nat} {s : Store} {ss : Saved} {rs : Stack}
  {hs : Headers} {x : Inputs} {vs : BIR.Generic.Values} {fs : Bounds.Ledger} {b : State}
  {i : BIR.Generic.Instruction} {k : Nat}

theorem exit_sound (stack : Suspended x ss rs)
    (hit : fetch q.ctx.code ⟨fn,s.block,s.pc⟩ = some i) (act : i.action = .trap kind)
    (ok : acceptRow q (walk q k) fn hs s ss fs t i.origin (.trap kind) = true)
    (edge : Edge w.mode (.run fn x (heads hs) (ss.map BIR.Saved.id) t) b) (vs) :
    After q w b (config w fn s vs rs) := by
  cases t <;> try contradiction
  obtain ⟨rfl,origin,allowed⟩ := of_decide_eq_true ok
  let st := machine fn s vs rs
  let e := terminalExit q.ctx.code w.mode st kind i.origin
  refine ⟨_,.one (tick (st := st) (w := world w rs) (c := .stop st e)
    (m := (world w rs).memory.unwind) hit (by rw [act]; rfl)
    (by simp only [execute,act,e,finish,world])),?_⟩
  by_cases pre : kind = 4
  · subst kind
    have empty : ss.isEmpty = true := by simpa using allowed
    cases ss <;> try contradiction
    cases stack
    by_cases mode : w.mode = .contract
    · simp [Edge,step,mode] at edge
      subst b
      exact .done ⟨st,e,rfl,by simp [e,terminalExit,st,machine,mode],rfl,mode⟩
    · simp [Edge,step,mode] at edge
      subst b
      exact .done ⟨st,e,rfl,by simp [e,terminalExit,st,machine,mode,origin],rfl,i,hit,origin⟩
  · simp [Edge,step,pre] at edge
    subst b
    exact .done ⟨st,e,by simp only [world,Control.restored],
      by simp [e,terminalExit,pre,origin],rfl,i,hit,origin⟩

theorem return_sound (bound : Bound q hs) (fits : Fits x s vs) (stack : Suspended x ss rs)
    (facts : Bounds.Sound x fs) (hit : fetch q.ctx.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) (act : i.action = .ret r)
    (ok : acceptRow q (walk q k) fn hs s ss fs t i.origin (.ret r) = true)
    (edge : Edge w.mode (.run fn x (heads hs) (ss.map BIR.Saved.id) t) b) :
    After q w b (config w fn s vs rs) := by
  cases stack with
  | nil =>
    cases t <;> try contradiction
    rename_i v
    have read : s.get (.reg r) = some v := of_decide_eq_true ok
    cases edge
    let st := machine fn s vs []
    exact ⟨_,.one (tick (st := st) (w := w) (c := .stop st (.returned (v.eval x)))
      (m := w.memory.unwind) hit plain (by simp only [execute,act,st,machine,frame,fits read,finish])),
      .done ⟨st,.returned (v.eval x),rfl,rfl,rfl⟩⟩
  | @push caller values saved rest g d live tail =>
    cases t <;> try contradiction
    rename_i v next
    simp only [acceptRow] at ok
    split at ok <;> try contradiction
    next read =>
      cases edge
      let a := BIR.Saved.mk g (frame caller values) d
      let st := machine fn s vs (a::rest)
      exact ⟨_,.one (tick (st := st) (w := world w (a::rest))
        (c := .run (a.resume rest (v.eval x))) (m := (world w (a::rest)).memory.leave) hit plain
        (by simp only [execute,act,st,machine,frame,fits read])),
        .live bound (live.write _ _ none) tail facts ok⟩

theorem accept_sound (ih : Sound q w (walk q k)) (bound : Bound q hs) (fits : Fits x s vs)
    (stack : Suspended x ss rs) (facts : Bounds.Sound x fs)
    (hit : fetch q.ctx.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) {a : Aggregate.Candidate} (act : i.action = a.action)
    (ok : acceptRow q (walk q k) fn hs s ss fs t i.origin a = true)
    (edge : Edge w.mode (.run fn x (heads hs) (ss.map BIR.Saved.id) t) b) :
    After q w b (config w fn s vs rs) := by
  let st := machine fn s vs rs
  let u := world w rs
  cases a with
  | literal d n =>
    exact .before (tick (st := st) (w := u) (m := u.memory) (c := .run (BIR.Generic.write st d n))
      hit plain (by simp only [execute,act,Aggregate.Candidate.action]))
      (ih bound (fits.write (.reg d) (.word n) none) stack facts ok edge)
  | copy d src take =>
    simp only [acceptRow] at ok
    split at ok <;> try contradiction
    next v read =>
      let kill := if take then some src else none
      exact .before (tick (st := st) (w := u) (m := u.memory) (c := .run (st.write d (v.eval x) kill))
        hit plain (by simp only [execute,act,Aggregate.Candidate.action,st,machine,frame,fits read,kill]))
        (ih bound (fits.write d v kill) stack facts ok edge)
  | jump j =>
    exact jump_sound ih bound fits stack facts (tick (st := st) (w := u) (m := u.memory)
      (c := .run (st.goto j)) hit plain (by simp only [execute,act,Aggregate.Candidate.action])) ok edge
  | branch => exact branch_sound ih bound fits stack facts hit act ok edge
  | operation op r =>
    cases t <;> try contradiction
    simp only [acceptRow] at ok
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨rfl,origin,_,read,just⟩ := checks
      exact perform_sound (r := r) bound fits stack facts hit plain act origin read just ok edge
  | ret => exact return_sound bound fits stack facts hit plain act ok edge
  | call d width g args data =>
    cases t <;> try contradiction
    simp only [acceptRow] at ok
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨_,eq,_,agree⟩ := checks
      cases eq
      obtain ⟨_,guard,done⟩ := Option.bind_eq_some_iff.mp edge
      cases done
      obtain ⟨vals,get,live⟩ := bind_sound (st := st) fits agree (guarded guard)
      exact ⟨_,.one (tick (st := st) (w := u) (m := u.memory.enter)
        (c := .run (enter st d g vals)) hit plain (by simp only [execute,act,Aggregate.Candidate.action,get])),
        .live bound live (.push fn d fits stack) facts ok⟩
  | trap => exact exit_sound stack hit act ok edge vs
  | switch | drop | borrow => contradiction

theorem walk_sound (q w k) : Sound q w (walk q k) := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok; contradiction
  | succ k ih =>
    intro fn hs s ss x vs rs fs t b bound fits stack facts ok edge
    simp only [walk] at ok
    split at ok <;> try contradiction
    next i hit =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      next checks => exact accept_sound ih bound fits stack facts hit checks.2 checks.1 ok edge

theorem simulation (q : Layout) (w) : Memory.Simulation q.ctx w (Related q w) where
  move := by
    intro a i b rel edge
    cases rel with
    | live bound fits stack facts ok => exact walk_sound q w _ bound fits stack facts ok edge
    | done => contradiction
  finish := by intro _ _ r; cases r with | done h => exact h
  stopped := by intro _ _ _ _ r; cases r; exact ⟨_,rfl⟩

theorem start {id : Nat} (ok : validates q id arity t = true) (x w) :
    Related q w (.run id x [] [] t) (entry id arity x w) := by
  refine .live (hs := []) (s := initial arity) (ss := []) (rs := []) (fs := [])
    (vs := actuals arity x) .nil ?_ .nil (fun _ m => nomatch m) ok
  intro i v read
  cases i with
  | reg => contradiction
  | slot i =>
    simp only [initial] at read
    split at read <;> try contradiction
    next lt => cases read; simp only [actuals,lt,ite_true,Value.eval]

end Oath.Source.Compose.Indexed
