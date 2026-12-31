import Oath.Source.Scalar.Simulation

namespace Oath.Source.Scalar
open Oath.BIR.Generic
open Oath.Ground (Eventually must)
set_option backward.match.sparseCases false

theorem stopped {s e w j} (h : Wide p (.stop s e,w) j) : False := by
  cases h with
  | canonical edge => obtain ⟨r,_⟩ := edge; exact nomatch r

theorem reaches (run : Eventually (must (Wide p)) (Post w ans) i) :
    ∃ n j, Ground.Path (Wide p) i n j ∧ Post w ans j := by
  induction run with
  | done _ h => exact ⟨0,_,.nil,h⟩
  | step _ _ h _ ih =>
    obtain ⟨_,edge⟩ := h.1
    obtain ⟨_,_,path,last⟩ := ih _ (h.2 _ edge)
    exact ⟨_,_,Ground.join (.more .nil edge) path,last⟩

theorem every_stop (run : Eventually (must (Wide p)) (Post w ans) i) :
    ∀ {n s e u}, Ground.Path (Wide p) i n (.stop s e,u) → Post w ans (.stop s e,u) := by
  induction run with
  | done _ h =>
    intro n s e u path
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,_⟩
    · exact h
    · obtain ⟨_,_,_,_,rfl⟩ := h; exact False.elim (stopped edge)
  | step _ _ h _ ih =>
    intro n s e u path
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,rest⟩
    · obtain ⟨_,bad⟩ := h.1; exact False.elim (stopped bad)
    · exact ih _ (h.2 _ edge) rest

-- A raw input denotes its low bits at the declared width. This is the
-- identity on every well-typed input, including signed bit patterns.
def entry (id : Nat) (f : Function) (x : Inputs) (w : World) : Config :=
  let args : Values := fun
    | .reg _ => none
    | .slot i => (byIndex f.params i).map fun a => .word (x i % 2^a.ty.width)
  (.run ⟨id,⟨0,0,args⟩,[]⟩,w)

theorem start (l : Layout) (f : Function) (x w) :
    entry l.entry f x w = (.run (state l x (initial f)),w) := by
  unfold entry state initial
  dsimp only
  congr 4
  funext j
  cases j with
  | reg => rfl
  | slot i => dsimp only; cases byIndex f.params i <;> rfl

-- No fuel bound or producer-supplied branch decisions occur in this
-- judgement. The first conjunct rules out divergence and stuck paths.
def Refines (p : Code) (id : Nat) (f : Function) : Prop :=
  ∀ x w, let i := entry id f x w
         let ans := f.eval w.mode x
         Eventually (must (Wide p)) (Post w ans) i ∧
         (∃ o n s origin, ans = some o ∧ Ground.Path (Wide p) i n
           (.stop s (o.exit origin),{w with memory := w.memory.unwind})) ∧
         ∀ {n s e u}, Ground.Path (Wide p) i n (.stop s e,u) → Post w ans (.stop s e,u)

theorem forward (ok : validates p l f = true) : Refines p l.entry f := by
  intro x w
  dsimp only
  rw [start]
  have run := walk_sound p l w x _ (s := initial f) (facts := []) (tr := f.tree)
    (fun _ _ h => nomatch h) ok
  obtain ⟨n,j,path,o,s,origin,ans,rfl⟩ := reaches run
  exact ⟨run,⟨o,n,s,origin,ans,path⟩,every_stop run⟩

theorem layout_entry (h : layout s f m = some l) : l.entry = m.entry := by
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem checked (ok : check s wire = true) :
    ∃ f m l, source s = some f ∧ V31.decodeModule wire = some m ∧ layout s f m = some l ∧
      validates m.image.code l f = true ∧ Refines m.image.code m.entry f := by
  cases src : source s with
  | none => simp [check,src] at ok
  | some f =>
    cases dec : V31.decodeModule wire with
    | none => simp [check,src,dec] at ok
    | some m =>
      cases typed : layout s f m with
      | none => simp [check,src,dec,typed] at ok
      | some l =>
        simp only [check,Id.run,src,dec,typed] at ok
        have h : Refines m.image.code l.entry f := forward ok
        rw [layout_entry typed] at h
        exact ⟨f,m,l,rfl,rfl,typed,ok,h⟩

end Oath.Source.Scalar
