import Oath.Source.Numeric.Simulation

namespace Oath.Source.Numeric
open BIR.Generic
open Ground (Eventually must)
set_option backward.match.sparseCases false

-- This condition is necessary even for *1, +(-0), -0 and /1. A bitcast
-- of the input would retain a signaling encoding; every arithmetic
-- successor quiets it. The validator always requires the source operation.
def signaling (f : FP) (x : Nat) := f.infinity < f.mag x ∧ f.mag x < f.nan

theorem no_elision {f : FP} (arithmetic : 16 ≤ k ∧ k ≤ 19)
    (same : (Real.binary f k).Allows (f.binary k x y) x) : ¬signaling f x := by
  intro bad
  simp only [Real.Allows,Real.arithmetic,ite_eq_left arithmetic] at same
  rw [Safety.nan_binary f (Nat.lt_of_le_of_lt arithmetic.2 (by decide)) (.inl bad.1)] at same
  exact Nat.not_lt_of_ge (Produced.quiet.mp same).2 bad.2

-- Canonical evaluation supplies a concrete observation for differential
-- checks. The universal statement below includes all other choices too.
def Tree.canonical (m : BIR.Mode) (x : Env) : Tree → Option Exit
  | .real o op a b k =>
    let v := op.eval (number (a.read x)) (number (b.read x))
    (k ()).canonical m (x.put o (.word v))
  | .lanes o t op a b c k =>
    (k ()).canonical m (x.put o (op.eval t (a.read x) (b.read x) (c.read x)))
  | .array o t vs k => (k ()).canonical m (x.put o (arrayValue x t vs))
  | .int o op a b k =>
    match op.run (number (a.read x)) (number (b.read x)) with
    | .error tag => some (.trap tag (some o))
    | .ok r => (k ()).canonical m (x.put o (.word r))
  | .test c y n =>
    if number (c.read x) = 1 then (y ()).canonical m x else (n ()).canonical m x
  | .ret v => some (.returned (v.read x))
  | .fail o tag => some (fault m o tag)
  | .outside => none

theorem Tree.canonical_sound {tr : Tree} (ok : tr.canonical m x = some e) : tr.Runs m x e := by
  induction tr generalizing x with
  | real o op a b k ih =>
    exact ⟨_,(op.choice 0 0 ..).mp (FP.Op.same ..),ih () ok⟩
  | lanes _ _ _ _ _ _ _ ih => exact ⟨_,.exact,ih () ok⟩
  | array _ _ _ _ ih => exact ih () ok
  | int _ _ _ _ _ ih =>
    rw [canonical] at ok
    rw [Runs]
    split at ok
    · next eq => rw [eq]; exact (Option.some.inj ok).symm
    · next eq => rw [eq]; exact ih () ok
  | test _ _ _ yes no =>
    rw [canonical] at ok
    rw [Runs]
    split at ok
    · next eq => rw [ite_eq_left eq]; exact yes () ok
    · next ne => rw [ite_eq_right ne]; exact no () ok
  | ret | fail => exact (Option.some.inj ok).symm
  | outside => contradiction

def entry (id : Nat) (f : Function) (x : Inputs) (w : World) : Config :=
  (.run ⟨id,⟨0,0,arguments f x⟩,[]⟩,w)

-- Arbitrary initial words (one per scalar or lane), memory, history and
-- mode. Every execution terminates. The two directions relate exact
-- exits, including the first fault's origin and the chosen float bits.
def Refines (p : Code) (id : Nat) (f : Function) : Prop :=
  ∀ x w, let i := entry id f x w
         let ans := f.body.Runs w.mode {inputs := x}
         Eventually (must (Wide p)) (Post w ans) i ∧
         (∀ e, ans e → ∃ n s, Ground.Path (Wide p) i n
           (.stop s e,{w with memory := w.memory.unwind})) ∧
         ∀ {n s e u}, Ground.Path (Wide p) i n (.stop s e,u) →
           ans e ∧ u = {w with memory := w.memory.unwind}

theorem refinement (ok : validates p l f = true) : Refines p l.entry f := by
  intro x w
  have sim := walk_sound p l w _ (forks := 0) (tr := f.body) (start f x) ok
  exact ⟨sim.total,sim.path,fun path => sim.every_stop path⟩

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
        have h : Refines m.image.code l.entry f := refinement ok
        rw [layout_entry typed] at h
        exact ⟨f,m,l,rfl,rfl,typed,ok,h⟩

end Oath.Source.Numeric
