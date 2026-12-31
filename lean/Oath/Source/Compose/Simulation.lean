import Oath.Source.Compose.Resolve
import Oath.Source.Compose.Paths

/- The mixed walk shares the source machine, operation theorem, stack
   and outcome relation with Aggregate. At a loop it reestablishes both
   the slot equalities and the interval invariant for the actual header. -/
namespace Oath.Source.Compose.Indexed
open Aggregate
open Control (world tick Segment)
open BIR.Generic (World Config fetch execute finish terminalExit word enter)
set_option backward.match.sparseCases false

inductive Bound (q : Layout) : Headers → Prop where
  | nil : Bound q []
  | cons {h hs k} : Bound q hs →
      walk q k h.fn (h::hs) h.store [] (ledger h.ranges) h.body = true → Bound q (h::hs)

theorem Bound.reenter (b : Bound q hs) (ok : find j hs = some (h,rest)) :
    rewind j (heads hs) = some ((h.label,h.body)::heads rest) ∧
    Bound q (h::rest) ∧ ∃ k, walk q k h.fn (h::rest) h.store [] (ledger h.ranges) h.body = true := by
  induction b with
  | nil => contradiction
  | @cons a xs k tail head ih =>
    rw [find] at ok
    change rewind j ((a.label,a.body)::heads xs) = _ ∧ _
    rw [rewind]
    split at ok
    · next eq => cases ok; rw [ite_eq_left eq]; exact ⟨rfl,.cons tail head,k,head⟩
    · next ne => rw [ite_eq_right ne]; exact ih ok

inductive Related (q : Layout) (w : World) : State → Config → Prop where
  | live {k fn hs s ss x vs rs fs t} :
      Bound q hs → Fits x s vs → Suspended x ss rs → Bounds.Sound x fs →
      walk q k fn hs s ss fs t = true →
      Related q w (.run fn x (heads hs) (ss.map BIR.Saved.id) t) (config w fn s vs rs)
  | done {o j} : Post q.ctx w o j → Related q w (.stop o) j

def After (q : Layout) (w : World) (b : State) (i : Config) :=
  ∃ j, Segment q.ctx.code i j ∧ Related q w b j

theorem After.before (hop : Control.Hop q.ctx.code i k) (p : After q w b k) : After q w b i := by
  obtain ⟨_,seg,r⟩ := p
  exact ⟨_,.more hop seg,r⟩

def Sound (q : Layout) (w : World) (go : Visit) :=
  ∀ {fn hs s ss x vs rs fs t b}, Bound q hs → Fits x s vs → Suspended x ss rs → Bounds.Sound x fs →
    go fn hs s ss fs t = true → Edge w.mode (.run fn x (heads hs) (ss.map BIR.Saved.id) t) b →
    After q w b (config w fn s vs rs)

variable {q : Layout} {w : World} {fn : Nat} {s : Store} {ss : Saved} {rs : Stack}
  {hs : Headers} {x : Inputs} {vs : BIR.Generic.Values} {fs : Bounds.Ledger} {b : State}
  {i : BIR.Generic.Instruction} {k : Nat}

theorem jump_sound (ih : Sound q w (walk q k)) (bound : Bound q hs) (fits : Fits x s vs)
    (stack : Suspended x ss rs) (facts : Bounds.Sound x fs)
    (hop : Control.Hop q.ctx.code (config w fn s vs rs) (config w fn (s.goto j) vs rs))
    (ok : jumpTo q (walk q k) fn hs s ss fs t j = true)
    (edge : Edge w.mode (.run fn x (heads hs) (ss.map BIR.Saved.id) t) b) :
    After q w b (config w fn s vs rs) := by
  cases t with
  | loop label env body =>
    simp only [jumpTo] at ok
    split at ok
    · exact .before hop (ih bound (fits.jump j) stack facts ok edge)
    split at ok <;> try contradiction
    next pins _ =>
      split at ok <;> try contradiction
      next checks =>
        obtain ⟨empty,aligned⟩ := checks
        cases ss <;> try contradiction
        cases stack; cases edge
        obtain ⟨ranges,_,pass⟩ := List.any_eq_true.mp ok
        obtain ⟨init,test⟩ := Bool.and_eq_true_iff.mp pass
        let head := Head.mk fn label j pins ranges (body ())
        exact ⟨_,.one hop,.live (hs := head::hs) (s := head.store) (.cons bound test)
          (transfer fits aligned j) .nil (maintains_sound init facts) test⟩
  | again label env =>
    simp only [jumpTo] at ok
    split at ok <;> try contradiction
    next h rest found =>
      split at ok
      · next eq =>
        subst j
        obtain ⟨first,keep⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨state,align⟩ := Bool.and_eq_true_iff.mp first
        obtain ⟨rfl,empty⟩ := of_decide_eq_true state
        cases ss <;> try contradiction
        cases stack
        obtain ⟨back,valid,n,head⟩ := bound.reenter found
        simp only [Edge,step,back,List.map_nil,pure,Option.some.injEq] at edge
        subst b
        exact ⟨_,.one hop,.live (hs := h::rest) (s := h.store) valid (transfer fits align _)
          .nil (maintains_sound keep facts) head⟩
      · exact .before hop (ih bound (fits.jump j) stack facts ok edge)
  | _ => exact .before hop (ih bound (fits.jump j) stack facts ok edge)

theorem perform_sound (bound : Bound q hs) (fits : Fits x s vs) (stack : Suspended x ss rs)
    (facts : Bounds.Sound x fs) (hit : fetch q.ctx.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) {op : Op} {r : Wiring} (row : i.action = r.action op)
    (origin : i.origin = some o) (read : (r.inputs op).map s.get = args.map some)
    (just : r.inferred = false ∨ Bounds.justified fs op args = true)
    (next : walk q k fn hs (s.write (r.output op) (apply op args)) ss (Bounds.record fs op args) (tail ()) = true)
    (edge : Edge w.mode (.run fn x (heads hs) (ss.map BIR.Saved.id) (.perform o op args tail root)) b) :
    After q w b (config w fn s vs rs) := by
  obtain ⟨out,run,edge⟩ := Option.bind_eq_some_iff.mp edge
  have safe : r.inferred = true → ∀ j, out ≠ .error j := by
    rintro inf j rfl
    rcases just with off|ok
    · rw [off] at inf; contradiction
    · exact Bounds.justified_sound facts ok j run
  have exec := operation (s := machine fn s vs rs) (fits.reads read) run safe row
    q.ctx.code w.mode (world w rs).memory
  cases out with
  | ok v =>
    cases edge
    rw [answer,← apply_eval run] at exec
    exact ⟨_,.one (tick (w := world w rs) hit plain exec),
      .live bound (fits.write _ _ none) stack (Bounds.record_sound facts run) next⟩
  | error j =>
    cases edge
    rw [answer,finish] at exec
    exact ⟨_,.one (tick (w := world w rs) hit plain exec),.done ⟨machine fn s vs rs,.trap j i.origin,
      by simp only [world,Control.restored],by rw [origin],rfl,i,hit,origin⟩⟩

theorem branch_sound (ih : Sound q w (walk q k)) (bound : Bound q hs) (fits : Fits x s vs)
    (stack : Suspended x ss rs) (facts : Bounds.Sound x fs)
    (hit : fetch q.ctx.code ⟨fn,s.block,s.pc⟩ = some i) (act : i.action = .branch c y n)
    (ok : acceptRow q (walk q k) fn hs s ss fs t i.origin (.branch c y n) = true)
    (edge : Edge w.mode (.run fn x (heads hs) (ss.map BIR.Saved.id) t) b) :
    After q w b (config w fn s vs rs) := by
  let st := machine fn s vs rs
  have hop {v} (h : s.get (.reg c) = some v) {test : Bool} (val : v.eval x = .word test.toNat) :
      Control.Hop q.ctx.code (config w fn s vs rs) (config w fn (s.goto (if test then y else n)) vs rs) := by
    have get : word st c = some test.toNat := by
      simp only [word,st,machine,frame,fits h,val]; rfl
    apply tick (st := st) (w := world w rs) (c := .run (st.goto (if test then y else n)))
      (m := (world w rs).memory) hit (by rw [act]; rfl)
    cases test <;> simp [execute,act,get]
  cases t with
  | test v yes no =>
    simp only [acceptRow] at ok
    split at ok <;> try contradiction
    next read =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,readWord,edge⟩ := Option.bind_eq_some_iff.mp edge
      have val := number_word readWord
      split at edge
      · next e =>
        subst a; cases edge
        rcases Bool.or_eq_true_iff.mp left with bad|pass
        · cases val.symm.trans (forced_sound facts bad)
        exact ⟨_,.one (hop read (test := true) val),.live bound (fits.jump y) stack
          (Bounds.assume_sound facts (taken := true) val) pass⟩
      · split at edge <;> try contradiction
        next e =>
          subst a; cases edge
          rcases Bool.or_eq_true_iff.mp right with bad|pass
          · cases val.symm.trans (forced_sound facts bad)
          exact ⟨_,.one (hop read (test := false) val),.live bound (fits.jump n) stack
            (Bounds.assume_sound facts (taken := false) val) pass⟩
  | _ =>
    simp only [acceptRow] at ok
    split at ok
    · next h => exact .before (hop h (test := true) rfl) (ih bound (fits.jump y) stack facts ok edge)
    · split at ok
      · next h => exact .before (hop h (test := false) rfl) (ih bound (fits.jump n) stack facts ok edge)
      · contradiction

end Oath.Source.Compose.Indexed
