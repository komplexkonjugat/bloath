import Oath.Source.Aggregate.Refinement
import Oath.Source.Numeric.Refinement
import Oath.Ground.Composition
import Oath.BIR.Generic.WideEdits

/- Complete executions, independent of validation fuel. A segment has
   positive length and a computable, unique first hop. In particular we
   can construct an infinite execution without choosing path witnesses. -/
namespace Oath.Source.Compose
open Ground (Eventually must)
open BIR.Generic (Code Config World Wide)
open Control (Infinite Segment)
set_option backward.match.sparseCases false

private theorem generate {α : Type} {r : α → α → Prop} {i : α} (next : α → α)
    (live : ∀ {n j}, Ground.Path r i n j → r j (next j)) : Infinite r i := by
  let run : Nat → α := Nat.rec i (fun _ x => next x)
  have reach (n : Nat) : Ground.Path r i n (run n) := by
    induction n with
    | zero => exact .nil
    | succ k ih => exact .more ih (live ih)
  exact ⟨run,rfl,fun n => live (reach n)⟩

theorem exclusive {p : Code} {goal : Config → Prop} {i : Config}
    (stop : ∀ {x y}, goal x → Wide p x y → False)
    (finite : Eventually (must (Wide p)) goal i) (inf : Infinite (Wide p) i) : False := by
  induction finite with
  | done _ h =>
    obtain ⟨run,rfl,edges⟩ := inf
    exact stop h (edges 0)
  | step _ _ h _ ih =>
    obtain ⟨run,rfl,edges⟩ := inf
    exact ih _ (h.2 _ (edges 0)) ⟨fun n => run (n+1),rfl,fun n => edges (n+1)⟩

namespace Memory
open Aggregate

abbrev Relation := State → Config → Prop

structure Simulation (q : Aggregate.Context) (w : World) (R : Relation) : Prop where
  move : ∀ {a i b}, R a i → Edge w.mode a b → ∃ j, Segment q.code i j ∧ R b j
  finish : ∀ {o j}, R (.stop o) j → Post q w o j
  stopped : ∀ {b s e u}, R b (.stop s e,u) → ∃ o, b = .stop o

variable {q : Aggregate.Context} {w : World} {R : Relation} {a b : State} {i j : Config}

theorem reaches (sim : Simulation q w R) (rel : R a i) (path : Ground.Path (Edge w.mode) a n b) :
    ∃ m j, Ground.Path (Wide q.code) i m j ∧ R b j := by
  induction path with
  | nil => exact ⟨_,_,.nil,rel⟩
  | more _ e ih =>
    obtain ⟨_,_,p,r⟩ := ih
    obtain ⟨_,seg,r⟩ := sim.move r e
    obtain ⟨_,t⟩ := seg.path
    exact ⟨_,_,Ground.join p t,r⟩

theorem total (sim : Simulation q w R) (rel : R a i)
    (path : Ground.Path (Edge w.mode) a n (.stop o)) :
    Eventually (must (Wide q.code)) (Post q w o) i := by
  suffices ∀ {b m}, Ground.Path (Edge w.mode) a m b →
      (∀ j, R b j → Eventually (must (Wide q.code)) (Post q w o) j) →
      Eventually (must (Wide q.code)) (Post q w o) i from
    this path fun _ r => .done _ (sim.finish r)
  intro b m p
  induction p with
  | nil => exact fun last => last _ rel
  | more _ e ih =>
    intro last
    apply ih
    intro j r
    obtain ⟨_,seg,next⟩ := sim.move r e
    exact seg.total (last _ next)

theorem cover (sim : Simulation q w R) (rel : R a i) (live : Defined w.mode a)
    (path : Ground.Path (Wide q.code) i n j) :
    ∃ k b, Ground.Path (Edge w.mode) a k b ∧ (R b j ∨ ∃ u, Segment q.code j u ∧ R b u) := by
  induction path with
  | nil => exact ⟨_,_,.nil,.inl rel⟩
  | @more _ before after _ edge ih =>
    have tail {b u} (seg : Segment q.code before u) (last : R b u) :
        R b after ∨ ∃ v, Segment q.code after v ∧ R b v := by
      cases seg with
      | one h => rw [h.unique edge]; exact .inl last
      | more h rest => rw [h.unique edge]; exact .inr ⟨_,rest,last⟩
    obtain ⟨_,b,p,r⟩ := ih
    rcases r with r|⟨_,seg,last⟩
    · cases b with
      | run =>
        obtain ⟨_,e⟩ := live p
        obtain ⟨_,seg,last⟩ := sim.move r e
        exact ⟨_,_,.more p e,tail seg last⟩
      | stop =>
        obtain ⟨_,_,rfl,_⟩ := sim.finish r
        exact False.elim (Scalar.stopped edge)
    · exact ⟨_,_,p,tail seg last⟩

theorem reverse (sim : Simulation q w R) (rel : R a i) (live : Defined w.mode a)
    (path : Ground.Path (Wide q.code) i n (.stop st e,u)) :
    ∃ k o, Ground.Path (Edge w.mode) a k (.stop o) ∧ Post q w o (.stop st e,u) := by
  obtain ⟨_,_,p,r⟩ := cover sim rel live path
  rcases r with r|⟨_,seg,_⟩
  · obtain ⟨_,rfl⟩ := sim.stopped r
    exact ⟨_,_,p,sim.finish r⟩
  · cases seg with
    | one h | more h _ => exact False.elim (Scalar.stopped h.edge)

theorem divergence (sim : Simulation q w R) (rel : R a i) (live : Defined w.mode a) :
    Infinite (Edge w.mode) a ↔ Infinite (Wide q.code) i := by
  constructor
  · rintro ⟨run,rfl,edges⟩
    have unique {m b} (p : Ground.Path (Edge w.mode) (run 0) m b) : b = run m := by
      induction p with
      | nil => rfl
      | more _ e ih => subst_vars; exact Option.some.inj (e.symm.trans (edges _))
    apply generate (Control.advance q.code)
    intro n j path
    obtain ⟨k,b,p,r⟩ := cover sim rel live path
    have next : ∃ u, Segment q.code j u := by
      rcases r with r|⟨_,seg,_⟩
      · rw [unique p] at r
        obtain ⟨_,seg,_⟩ := sim.move r (edges k)
        exact ⟨_,seg⟩
      · exact ⟨_,seg⟩
    obtain ⟨_,seg⟩ := next
    cases seg with
    | one h | more h _ => rw [h.value]; exact h.edge
  · intro inf
    apply generate (fun s => (step w.mode s).getD s)
    intro n b path
    cases b with
    | stop =>
      exact False.elim (exclusive (by rintro _ _ ⟨_,_,rfl,_⟩ e; exact Scalar.stopped e)
        (total sim rel path) inf)
    | run =>
      obtain ⟨_,edge⟩ := live path
      unfold Edge at edge ⊢
      rw [edge]; rfl

theorem aggregate (q w) : Simulation q w (Related q w) where
  move := match_edge
  finish := by intro _ _ r; cases r with | done h => exact h
  stopped := by intro _ _ _ _ r; cases r; exact ⟨_,rfl⟩

end Memory
end Oath.Source.Compose
