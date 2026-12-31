import Oath.Source.Numeric.Operations

/- Complete sets of observations. Every Wide execution terminates in
   the source relation. Every choice in that relation has a path in the
   original code, including choices exposed by later bitcasts. -/
namespace Oath.Source.Numeric
open BIR.Generic
open Ground (Eventually must)
set_option backward.match.sparseCases false

def Post (w : World) (ans : Exit → Prop) (j : Config) : Prop :=
  ∃ s e, ans e ∧ j = (.stop s e,{w with memory := w.memory.unwind})

structure Sim (p : Code) (w : World) (ans : Exit → Prop) (start : Config) : Prop where
  total : Eventually (must (Wide p)) (Post w ans) start
  path : ∀ e, ans e → ∃ n s, Ground.Path (Wide p) start n
    (.stop s e,{w with memory := w.memory.unwind})

variable {start : Config}

theorem Sim.every_stop (h : Sim p w ans start)
    (path : Ground.Path (Wide p) start n (.stop s e,u)) :
    ans e ∧ u = {w with memory := w.memory.unwind} := by
  have run := h.total
  clear h
  induction run generalizing n with
  | done _ post =>
    obtain ⟨_,_,ok,rfl⟩ := post
    rcases Ground.first path with ⟨_,eq⟩|⟨_,_,step,_⟩
    · cases eq; exact ⟨ok,rfl⟩
    · exact False.elim (Scalar.stopped step)
  | step _ _ h _ ih =>
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,rest⟩
    · obtain ⟨_,bad⟩ := h.1; exact False.elim (Scalar.stopped bad)
    · exact ih _ (h.2 _ edge) rest

theorem Sim.before (unique : ∀ j, Wide p start j ↔ j = next)
    (tail : Sim p w ans next) : Sim p w ans start := by
  have edge := (unique _).mpr rfl
  constructor
  · refine .step _ (· = next) ⟨⟨_,edge⟩,fun j h => (unique j).mp h⟩ ?_
    rintro _ rfl; exact tail.total
  · intro e ok
    obtain ⟨_,_,path⟩ := tail.path e ok
    exact ⟨_,_,Ground.join (.more .nil edge) path⟩

private theorem widen {ans other : Exit → Prop} (weaken : ∀ e, ans e → other e)
    (run : Eventually (must (Wide p)) (Post w ans) i) :
    Eventually (must (Wide p)) (Post w other) i := by
  induction run with
  | done _ ok =>
    obtain ⟨s,e,h,rfl⟩ := ok
    exact .done _ ⟨s,e,weaken e h,rfl⟩
  | step _ _ step _ ih => exact .step _ _ step ih

theorem Sim.choose {α : Type} {a : α} {allowed : α → Prop} {next : α → Config} {tail : α → Exit → Prop}
    (edge : ∀ j, Wide p start j ↔ ∃ r, allowed r ∧ j = next r)
    (live : allowed a)
    (rest : ∀ r, allowed r → Sim p w (tail r) (next r)) :
    Sim p w (fun e => ∃ r, allowed r ∧ tail r e) start := by
  constructor
  · refine .step _ (fun j => ∃ r, allowed r ∧ j = next r)
      ⟨⟨_,(edge _).mpr ⟨a,live,rfl⟩⟩,fun j h => (edge j).mp h⟩ ?_
    rintro _ ⟨r,ok,rfl⟩
    exact widen (fun _ h => ⟨r,ok,h⟩) (rest r ok).total
  · rintro e ⟨r,ok,h⟩
    obtain ⟨_,_,path⟩ := (rest r ok).path e h
    exact ⟨_,_,Ground.join (.more .nil ((edge _).mpr ⟨r,ok,rfl⟩)) path⟩

theorem ordinary (hit : fetch p (point s) = some i) (plain : i.action.floating = false)
    (run : execute p w.mode s w.memory i = .tick c m) (j) :
    Wide p (.run s,w) j ↔ j = (c,{w with memory := m}) :=
  ⟨fun h => (tick_iff hit w run).mp (Wide.ordinary hit plain h),
   fun eq => .canonical ((tick_iff hit w run).mpr eq)⟩

theorem terminal (hit : fetch p (point s) = some i) (plain : i.action.floating = false)
    (run : execute p w.mode s w.memory i = finish s w.memory e) :
    Sim p w (fun r => r = e) (.run s,w) := by
  apply Sim.before (ordinary hit plain run)
  refine ⟨.done _ ⟨s,e,rfl,rfl⟩,?_⟩
  rintro _ rfl
  exact ⟨0,s,.nil⟩

theorem Move.step {k : Move} {v : Value}
    (hit : fetch p (point s) = some i) (act : i.action = k.action d r take)
    (valid : k.valid v.ty) (get : s.frame.get r = some (v.read x)) (fits : v.ty.Fits (v.read x))
    (w : World) (j) :
    Wide p (.run s,w) j ↔ j = (.run (s.write d (v.read x) (if take then some r else none)),w) := by
  cases k with
  | plain =>
    apply ordinary hit (by rw [act]; rfl) (m := w.memory)
    simp only [execute,act,action,get]
  | real f =>
    have ty : v.ty = .float f := of_decide_eq_true valid
    rw [ty] at fits
    obtain ⟨n,eq,size⟩ := fits
    rw [eq] at get ⊢
    exact Wide.copy hit act get size
  | lanes t data =>
    obtain ⟨ty,bounds⟩ := of_decide_eq_true valid
    rw [ty] at fits
    obtain ⟨xs,eq,words⟩ := fits
    have pass : t.valid (.move r take) := Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounds,rfl⟩
    have run : t.eval s (.move r take) = some (v.read x) :=
      Simd.move_iff.mpr ⟨pass,xs,eq ▸ get,words,eq⟩
    have kill : (Simd.Op.move r take).kill = if take then some r else none := by cases take <;> rfl
    rw [Wide.simd_iff hit act run,kill]
    constructor
    · rintro ⟨_,h,rfl⟩
      rw [h.exact (fun _ _ _ bad => nomatch bad) (fun _ bad => nomatch bad)]
    · exact fun eq => ⟨_,.same,eq⟩

end Oath.Source.Numeric
