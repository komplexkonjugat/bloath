import Oath.Source.Control.Calls

namespace Oath.Source.Control
open Scalar (Value Inputs Store Facts Holds Row)
open BIR.Generic (World Config fetch execute finish)
set_option backward.match.sparseCases false

theorem known_branch {q : Context} (h : Fits x s vs) (hit : fetch q.code (d.site s) = some i)
    (act : i.action = .branch c y n) (lit : (s.get (.reg c)).bind Scalar.known = some b)
    (w ss) : Hop q.code (config w d s vs ss)
      (config w d (s.goto (if b = 1 then y else n)) vs ss) := by
  obtain ⟨v,read,known⟩ := Option.bind_eq_some_iff.mp lit
  have val : v.eval x = b ∧ v.ty = .boolean := by
    cases v with
    | lit t a => cases t <;> cases known; exact ⟨rfl,rfl⟩
    | _ => contradiction
  have word := h.word read d ss
  have small := v.bound x
  rw [val.1] at word small
  rw [val.2] at small
  apply tick (st := machine d s vs ss) (w := world w ss) (m := (world w ss).memory)
    (c := .run ((machine d s vs ss).goto (if b = 1 then y else n))) hit (by rw [act]; rfl)
  by_cases one : b = 1
  · simp only [execute,act,word,ite_eq_left one]
  · have zero := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ small) one))
    simp only [execute,act,word,ite_eq_right one,ite_eq_left zero]

theorem branch_sound (a : Admitted q d) (heads : Bound q d hs)
    (stack : Stack q d.f.result cs ss) (h : Fits x s vs) (factsOk : Holds x facts)
    (hit : fetch q.code (d.site s) = some i) (act : i.action = .branch c y n)
    (read : s.get (.reg c) = some v) (ty : v.ty = .boolean)
    (yesOk : Checked q d hs (s.goto y) ((v,true)::facts) (yes ()))
    (noOk : Checked q d hs (s.goto n) ((v,false)::facts) (no ())) (w) :
    Progress q w (.run d.fn x (loops hs) cs (.test v yes no)) (config w d s vs ss) := by
  have hitWord := h.word read d ss
  by_cases test : v.eval x = 1
  · refine ⟨_,_,?_,.one (tick (st := machine d s vs ss) (w := world w ss)
      (c := .run ((machine d s vs ss).goto y)) (m := (world w ss).memory)
      hit (by rw [act]; rfl) ?_),.live (s := s.goto y) a heads (h.jump y)
      (Scalar.remembers (b := true) factsOk test) stack yesOk⟩
    · rw [Edge,step,ite_eq_left test]
    · simp only [execute,act,hitWord,ite_eq_left test]
  · have small := v.bound x
    rw [ty] at small
    have zero := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ small) test))
    refine ⟨_,_,?_,.one (tick (st := machine d s vs ss) (w := world w ss)
      (c := .run ((machine d s vs ss).goto n)) (m := (world w ss).memory)
      hit (by rw [act]; rfl) ?_),.live (s := s.goto n) a heads (h.jump n)
      (Scalar.remembers (b := false) factsOk zero) stack noOk⟩
    · rw [Edge,step,ite_eq_right test]
    · simp only [execute,act,hitWord,ite_eq_right test,ite_eq_left zero]

theorem calc_sound (a : Admitted q d) (heads : Bound q d hs)
    (stack : Stack q d.f.result cs ss) (h : Fits x s vs) (factsOk : Holds x facts)
    (hit : fetch q.code (d.site s) = some i) (act : i.action = op.action dst l r inf)
    (left : s.get (.reg l) = some u) (right : s.get (.reg r) = some v)
    (tu : u.ty = op.input) (tv : v.ty = op.input) (origin : i.origin = some o)
    (just : inf = false ∨ inferred facts u v op = true)
    (tail : Checked q d hs (s.write (.reg dst) (.app op u v)) facts (next ())) (w) :
    Progress q w (.run d.fn x (loops hs) cs (.perform o op u v next)) (config w d s vs ss) := by
  have ordinary : i.action.floating = false := by rw [act]; exact op.ordinary ..
  have exec := operation factsOk just (h.word left d ss) (h.word right d ss) tu tv q.code
    (world w ss) act
  cases run : op.run (u.eval x) (v.eval x) with
  | error e =>
    rw [run] at exec
    refine ⟨.stop (.trap e d.fn o),_,?_,.one (tick hit ordinary exec),
      .done ⟨machine d s vs ss,.trap e i.origin,?_,⟨_,a.2,rfl⟩,⟨i,hit,origin⟩,?_⟩⟩
    · rw [Edge,step,run]
    · simp only [world,restored]
    · rw [origin]
  | ok r =>
    rw [run] at exec
    refine ⟨_,_,?_,.one (tick hit ordinary exec),.live (s := s.write (.reg dst) (.app op u v))
      a heads (h.write _ _ none) factsOk stack tail⟩
    rw [Edge,step,run]

theorem accept_sound (valid : validates q = true) (ih : Sound q w d hs x cs ss (walk q d k))
    (a : Admitted q d) (heads : Bound q d hs)
    (stack : Stack q d.f.result cs ss) (h : Fits x s vs) (factsOk : Holds x facts)
    (hit : fetch q.code (d.site s) = some i) (act : i.action = candidate.action)
    (ok : accept q d (walk q d k) forks hs s facts t i.origin candidate = true) :
    Progress q w (.run d.fn x (loops hs) cs t) (config w d s vs ss) := by
  cases candidate with
  | direct =>
    cases t with
    | call => exact call_sound valid a heads stack h factsOk hit act ok w
    | _ => contradiction
  | simple row =>
    cases row with
    | literal dst n =>
      simp only [accept] at ok
      split at ok <;> try contradiction
      next ty _ =>
        split at ok <;> try contradiction
        next small =>
          have live : Fits x (s.write (.reg dst) (.lit ty n))
              ((frame s vs).write (.reg dst) (.word ((Value.lit ty n).eval x))).get :=
            h.write _ _ none
          rw [Value.eval,Nat.mod_eq_of_lt small] at live
          exact .before (tick (st := machine d s vs ss) (w := world w ss)
            (m := (world w ss).memory) (c := .run (BIR.Generic.write (machine d s vs ss) dst n))
            hit (by rw [act]; rfl) (by simp only [execute,act,Candidate.action,Row.action]))
            (ih live factsOk ok)
    | copy dst src take =>
      simp only [accept] at ok
      split at ok <;> try contradiction
      next v read =>
        split at ok <;> try contradiction
        have value : (machine d s vs ss).frame.get src = some (.word (v.eval x)) := h read
        let kill := if take then some src else none
        exact .before (tick (st := machine d s vs ss) (w := world w ss) (m := (world w ss).memory)
          (c := .run ((machine d s vs ss).write dst (.word (v.eval x)) kill))
          hit (by rw [act]; rfl) (by simp only [execute,act,Candidate.action,Row.action,value,kill]))
          (ih (h.write dst v kill) factsOk ok)
    | jump j =>
      exact jump_sound ih a heads stack h factsOk (tick (st := machine d s vs ss)
        (w := world w ss) (m := (world w ss).memory) (c := .run ((machine d s vs ss).goto j))
        hit (by rw [act]; rfl) (by simp only [execute,act,Candidate.action,Row.action])) ok
    | «calc» op dst l r inf =>
      cases t with
      | perform o u lhs rhs next =>
        simp only [accept] at ok
        split at ok <;> try contradiction
        next checks =>
          obtain ⟨rfl,left,right,tl,tr,_,origin,just⟩ := checks
          exact calc_sound a heads stack h factsOk hit act left right tl tr origin just ⟨_,_,ok⟩ w
      | _ => contradiction
    | branch c y n =>
      simp only [accept] at ok
      split at ok
      · next b lit =>
          exact .before (known_branch h hit act lit w ss) (ih (h.jump _) factsOk ok)
      cases t with
      | test v yes no =>
        simp only at ok
        split at ok <;> try contradiction
        next checks =>
          obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
          exact branch_sound a heads stack h factsOk hit act checks.1 checks.2.1
            ⟨_,_,left⟩ ⟨_,_,right⟩ w
      | _ => contradiction
    | ret r =>
      cases t with
      | ret v =>
        obtain ⟨read,ty⟩ := of_decide_eq_true ok
        exact return_sound stack h hit act read ty hs w
      | _ => contradiction
    | trap e =>
      cases t with
      | fail j o =>
        obtain ⟨rfl,origin,_⟩ := of_decide_eq_true ok
        exact trap_sound a stack hit act origin hs x vs w
      | _ => contradiction

theorem walk_sound (valid : validates q = true) (a : Admitted q d) (heads : Bound q d hs)
    (stack : Stack q d.f.result cs ss) (w x n) : Sound q w d hs x cs ss (walk q d n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ ok; contradiction
  | succ k ih =>
    intro s vs facts t forks h holds ok
    simp only [walk] at ok
    split at ok <;> try contradiction
    next i hit =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      next act => exact accept_sound valid ih a heads stack h holds hit act ok

theorem progress (valid : validates q = true) (rel : Related q w (.run fn x ls cs t) i) :
    Progress q w (.run fn x ls cs t) i := by
  cases rel with
  | live a heads h holds stack pass =>
    obtain ⟨n,forks,ok⟩ := pass
    exact walk_sound valid a heads stack w _ n h holds ok

end Oath.Source.Control
