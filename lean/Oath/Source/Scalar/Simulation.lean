import Oath.Source.Scalar.Operations
import Oath.Ground.Total

/- The simulation is universal in the initial words, mode and world.
   At every reachable point it determines the whole Wide successor.
   A scalar exit unwinds memory and preserves the observation history. -/
namespace Oath.Source.Scalar
open Oath.BIR.Generic
open Oath.Ground (Eventually must)
set_option backward.match.sparseCases false

def state (l : Layout) (x : Inputs) (s : Store) : State :=
  ⟨l.entry,⟨s.block,s.pc,fun j => (s.get j).map fun v => .word (v.eval x)⟩,[]⟩

theorem state_write (l x s d v k) :
    state l x (s.write d v k) = (state l x s).write d (.word (v.eval x)) k := by
  unfold state BIR.Stack.write BIR.Frame.write
  congr 2
  funext j
  by_cases dst : j = d <;> by_cases kill : some j = k <;> simp [dst,kill]

theorem state_read {s : Store} (h : s.get r = some v) (l x) :
    (state l x s).frame.get r = some (.word (v.eval x)) := by
  simp only [state,h,Option.map_some]

theorem state_word {s : Store} (h : s.get (.reg r) = some v) (l x) :
    word (state l x s) r = some (v.eval x) := by
  rw [word,state_read h]; rfl

def Outcome.exit (origin : BIR.Origin) : Outcome → Exit
  | .returned n => .returned (.word n)
  | .denied => .denied
  | .trap k => .trap k origin

def Post (w : World) (ans : Option Outcome) (j : Config) : Prop :=
  ∃ o s origin, ans = some o ∧ j = (.stop s (o.exit origin),{w with memory := w.memory.unwind})

abbrev Sim (p : Code) (w : World) (ans : Option Outcome) (s : State) :=
  Eventually (must (Wide p)) (Post w ans) (.run s,w)

theorem tick (hit : fetch p (point s) = some i) (ordinary : i.action.floating = false)
    (step : execute p w.mode s w.memory i = .tick c m)
    (rest : Eventually (must (Wide p)) (Post w ans) (c,{w with memory := m})) :
    Sim p w ans s := by
  refine .step _ (· = (c,{w with memory := m})) ⟨⟨_,.canonical ((tick_iff hit w step).mpr rfl)⟩,
    fun _ e => (tick_iff hit w step).mp (Wide.ordinary hit ordinary e)⟩ ?_
  rintro _ rfl; exact rest

theorem terminal (hit : fetch p (point s) = some i) (ordinary : i.action.floating = false)
    (step : execute p w.mode s w.memory i = finish s w.memory (o.exit i.origin)) :
    Sim p w (some o) s :=
  tick hit ordinary step (.done _ ⟨o,s,i.origin,rfl,rfl⟩)

def Sound (p : Code) (l : Layout) (w : World) (x : Inputs) (go : Go) :=
  ∀ {s facts tr}, Holds x facts → go s facts tr = true →
    Sim p w (tr.eval w.mode x) (state l x s)

private theorem literal_known (h : known v = some n) (x) : v.eval x = n := by
  cases v with
  | lit t a => cases t <;> cases h; rfl
  | _ => contradiction

private theorem branch_tail (ih : Sound p l w x go) (h : Holds x facts)
    (ok : branch go s facts tr c y n = true) (boolean : c.ty = .boolean) :
    Sim p w (tr.eval w.mode x) (state l x (s.goto (if c.eval x = 1 then y else n))) := by
  unfold branch at ok
  split at ok
  · next eq => rw [literal_known eq]; exact ih h ok
  · cases tr with
    | branch v yes no =>
      simp only at ok
      split at ok <;> try contradiction
      rename_i pair
      have eq := pair.1
      subst c
      have small := v.bound x
      rw [boolean] at small
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      rw [Tree.eval]
      by_cases yesCase : v.eval x = 1
      · rw [ite_eq_left yesCase,ite_eq_left yesCase]
        exact ih (remembers (b := true) h yesCase) left
      · have zero := Nat.eq_zero_of_le_zero
          (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ small) yesCase))
        rw [ite_eq_right yesCase,ite_eq_right yesCase]
        exact ih (remembers (b := false) h zero) right
    | _ => contradiction

theorem branch_step (ih : Sound p l w x go) (h : Holds x facts)
    (hit : fetch p (site l s) = some i) (act : i.action = .branch r y n)
    (read : s.get (.reg r) = some v) (ty : v.ty = .boolean)
    (ok : branch go s facts tr v y n = true) :
    Sim p w (tr.eval w.mode x) (state l x s) := by
  have tail := branch_tail ih h ok ty
  apply tick (s := state l x s) hit (by rw [act]; rfl) (m := w.memory)
    (c := .run (state l x (s.goto (if v.eval x = 1 then y else n)))) _ tail
  have small := v.bound x
  rw [ty] at small
  simp only [execute,act,state_word read l x]
  by_cases test : v.eval x = 1
  · rw [ite_eq_left test,ite_eq_left test]; rfl
  · have zero := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ small) test))
    rw [ite_eq_right test,ite_eq_left zero,ite_eq_right test]; rfl

theorem accept_sound (ih : Sound p l w x go) (h : Holds x facts)
    (hit : fetch p (site l s) = some i) (act : i.action = row.action)
    (ok : accept l go s facts tr row = true) :
    Sim p w (tr.eval w.mode x) (state l x s) := by
  cases row with
  | literal d n =>
    simp only [accept] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    next small =>
      have tail := ih h ok
      rw [state_write,Value.eval,Nat.mod_eq_of_lt small] at tail
      apply tick (s := state l x s) hit (by rw [act]; rfl) (m := w.memory)
        (c := .run (write (state l x s) d n)) _ tail
      simp only [execute,act,Row.action]
  | copy d r take =>
    simp only [accept] at ok
    split at ok <;> try contradiction
    next v read =>
      split at ok <;> try contradiction
      have tail := ih h ok
      rw [state_write] at tail
      apply tick (s := state l x s) hit (by rw [act]; rfl) (m := w.memory)
        (c := .run ((state l x s).write d (.word (v.eval x)) (if take then some r else none))) _ tail
      simp only [execute,act,Row.action,state_read read l x]
  | jump j =>
    apply tick (s := state l x s) hit (by rw [act]; rfl) (m := w.memory)
      (c := .run ((state l x s).goto j)) _ (ih h ok)
    simp only [execute,act,Row.action]
  | «calc» op d a b inf =>
    cases tr with
    | perform k u v next =>
      simp only [accept] at ok
      split at ok <;> try contradiction
      next checks =>
        obtain ⟨rfl,left,right,tu,tv,_,just⟩ := checks
        have step := Op.guarded_step h just (state_word left l x) (state_word right l x) tu tv p w act
        have ordinary : i.action.floating = false := by rw [act]; exact Op.ordinary ..
        rw [Tree.eval]
        cases run : k.run (u.eval x) (v.eval x) with
        | error e =>
          rw [run] at step
          exact terminal (o := .trap e) hit ordinary step
        | ok r =>
          rw [run] at step
          have tail := ih h ok
          rw [state_write] at tail
          exact tick hit ordinary step tail
    | _ => contradiction
  | branch r y n =>
    simp only [accept] at ok
    split at ok <;> try contradiction
    next v read =>
      split at ok <;> try contradiction
      next ty => exact branch_step ih h hit act read ty ok
  | ret r =>
    cases tr with
    | ret v =>
      have read := (of_decide_eq_true ok).1
      apply terminal (s := state l x s) (o := .returned (v.eval x)) hit (by rw [act]; rfl)
      have nil : (state l x s).saved = [] := rfl
      simp only [execute,act,Row.action,state_read read l x,nil,Outcome.exit]
    | _ => contradiction
  | trap k =>
    cases tr with
    | fail j =>
      obtain ⟨rfl,_⟩ := of_decide_eq_true ok
      apply terminal (s := state l x s) (o := fault w.mode k) hit (by rw [act]; rfl)
      have nil : (state l x s).saved = [] := rfl
      by_cases pre : k = 4 <;> cases w.mode <;>
        simp [execute,act,Row.action,terminalExit,pre,nil,fault,Outcome.exit]
    | _ => contradiction

theorem walk_sound (p l w x n) : Sound p l w x (walk p l n) := by
  induction n with
  | zero => intro s facts tr _ ok; contradiction
  | succ n ih =>
    intro s facts tr h ok
    simp only [walk] at ok
    split at ok <;> try contradiction
    next i hit =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      next act => exact accept_sound ih h hit act.symm ok

end Oath.Source.Scalar
