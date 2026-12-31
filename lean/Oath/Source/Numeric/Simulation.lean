import Oath.Source.Numeric.Steps

namespace Oath.Source.Numeric
open BIR.Generic
set_option backward.match.sparseCases false

def Sound (p : Code) (l : Layout) (w : World) (go : Go) :=
  ∀ {forks s tr x vs}, Fits x s vs → go forks s tr = true →
    Sim p w (tr.Runs w.mode x) (.run (machine l s vs),w)

variable {k : Unit → Tree} {go : Go}

theorem real_step {op : Real} (ih : Sound p l w go) (h : Fits x s vs)
    (hit : fetch p (site l s) = some i) (act : i.action = .fp (.reg d) (op.instruction r q))
    (valid : op.valid) (left : s.get (.reg r) = some a) (right : s.get (.reg q) = some b)
    (ta : a.ty = op.input) (tb : b.ty = op.input)
    (ok : go forks (resume s d op.output o) (k ()) = true) :
    Sim p w ((Tree.real o op a b k).Runs w.mode x) (.run (machine l s vs),w) := by
  have scalar : op.input.scalar = true := by
    cases op with
    | bits _ dir => cases dir <;> rfl
    | _ => rfl
  have run := Real.agrees valid (h.operand left ta scalar l) (h.operand right tb scalar l)
  have kill : (op.instruction r q).kill = none := by cases op <;> rfl
  let base := op.eval (number (a.read x)) (number (b.read x))
  refine Sim.choose (a := base) (allowed := op.Allows base)
    (next := fun n => (.run ((machine l s vs).write (.reg d) (.word n)),w))
    (tail := fun n => (k ()).Runs w.mode (x.put o (.word n))) ?_ ?_ ?_
  · intro j
    rw [Wide.float_iff hit act run,kill]
    simp only [Real.choice,base]
  · exact (op.choice r q ..).mp (FP.Op.same ..)
  · intro n allowed
    exact ih (h.resume d o (Real.typed run allowed)) ok

theorem lane_step {op : Lane} {t : Simd} (ih : Sound p l w go) (h : Fits x s vs)
    (hit : fetch p (site l s) = some i)
    (act : i.action = .simd (.reg d) t (op.instruction r q z) data)
    (valid : op.valid t) (ra : s.get (.reg r) = some a) (rb : s.get (.reg q) = some b)
    (rc : s.get (.reg z) = some c) (types : (a.ty,b.ty,c.ty) = op.inputs t)
    (ok : go forks (resume s d (op.output t) o) (k ()) = true) :
    Sim p w ((Tree.lanes o t op a b c k).Runs w.mode x) (.run (machine l s vs),w) := by
  obtain ⟨ta,bc⟩ := Prod.mk.inj (types.trans (Prod.eta _).symm)
  obtain ⟨tb,tc⟩ := Prod.mk.inj (bc.trans (Prod.eta _).symm)
  obtain ⟨readA,goodA⟩ := h.atReg ra ta l
  obtain ⟨readB,goodB⟩ := h.atReg rb tb l
  obtain ⟨readC,goodC⟩ := h.atReg rc tc l
  have run := Lane.agrees valid readA goodA readB goodB readC goodC
  have kill : (op.instruction r q z).kill = none := by cases op <;> rfl
  let base := op.eval t (a.read x) (b.read x) (c.read x)
  refine Sim.choose (a := base) (allowed := op.Allows t base)
    (next := fun v => (.run ((machine l s vs).write (.reg d) v),w))
    (tail := fun v => (k ()).Runs w.mode (x.put o v)) ?_ .exact ?_
  · intro j
    rw [Wide.simd_iff hit act run,kill]
    simp only [Lane.choice,base]
  · intro v allowed
    exact ih (h.resume d o (Lane.typed run allowed)) ok

theorem checked_step {op : Scalar.Op} (ih : Sound p l w go) (h : Fits x s vs)
    (hit : fetch p (site l s) = some i) (act : i.action = op.action d r q false)
    (origin : i.origin = some o)
    (left : s.get (.reg r) = some a) (right : s.get (.reg q) = some b)
    (ta : a.ty = .word op.input) (tb : b.ty = .word op.input)
    (ok : go forks (resume s d (.word op.output) o) (k ()) = true) :
    Sim p w ((Tree.int o op a b k).Runs w.mode x) (.run (machine l s vs),w) := by
  have arg := h.operand left ta rfl l
  have step := int_step (op := op) arg (h.operand right tb rfl l) p w act
  have plain : i.action.floating = false := by rw [act]; exact op.ordinary ..
  cases run : op.run (number (a.read x)) (number (b.read x)) with
  | error e =>
    rw [run,origin] at step
    have eq : (Tree.int o op a b k).Runs w.mode x = fun e' => e' = .trap e (some o) := by
      funext e'; rw [Tree.Runs,run]
    rw [eq]
    exact terminal hit plain step
  | ok r =>
    rw [run] at step
    have eq : (Tree.int o op a b k).Runs w.mode x = (k ()).Runs w.mode (x.put o (.word r)) := by
      funext e'; rw [Tree.Runs,run]
    rw [eq]
    have good : Ty.Fits (.word r) (.word op.output) := ⟨_,rfl,op.small (operand_iff.mp arg).2 run⟩
    exact Sim.before (ordinary hit plain step) (ih (h.resume d o good) ok)

theorem shift_step {op : Scalar.Op} (ih : Sound p l w go) (h : Fits x s vs)
    (hit : fetch p (site l s) = some i) (act : i.action = op.action d r q inf)
    (left : s.get (.reg r) = some a) (right : s.get (.reg q) = some b)
    (ta : a.ty = .word op.input) (tb : b.ty = .word op.input) (safe : shift op b = true)
    (ok : go forks (resume s d (.word op.output) o) (k ()) = true) :
    Sim p w ((Tree.int o op a b k).Runs w.mode x) (.run (machine l s vs),w) := by
  obtain ⟨t,j,v,rfl,run⟩ := shift_safe safe x (number (a.read x))
  obtain ⟨lft,ha⟩ := operand_iff.mp (h.operand left ta rfl l)
  obtain ⟨rgt,hb⟩ := operand_iff.mp (h.operand right tb rfl l)
  have agree := (Scalar.arithmetic_agrees ..).symm.trans run
  have pass := arithmetic_success lft rgt ha hb agree w.memory d i.origin
  have step : execute p w.mode (machine l s vs) w.memory i =
      .tick (.run (BIR.Generic.write (machine l s vs) d v)) w.memory := by
    cases inf <;> simp only [execute,act,Scalar.Op.action,ite_true,Bool.false_eq_true,ite_false,
      pass.2.2.1,pass.2.2.2]
  have eq : (Tree.int o (.checked t j) a b k).Runs w.mode x = (k ()).Runs w.mode (x.put o (.word v)) := by
    funext e; rw [Tree.Runs,Scalar.Op.run,run]
  rw [eq]
  have good : Ty.Fits (.word v) (.word (.number t)) := ⟨_,rfl,calculate_range agree⟩
  exact Sim.before (ordinary hit (by rw [act]; rfl) step) (ih (h.resume d o good) ok)

private theorem literal_known (h : known v = some n) (x) : number (v.read x) = n := by
  cases v with
  | lit t a =>
    cases t with
    | word u => cases u <;> cases h; rfl
    | _ => contradiction
  | _ => contradiction

theorem branch_step (ih : Sound p l w go) (h : Fits x s vs)
    (hit : fetch p (site l s) = some i) (act : i.action = .branch r y n)
    (get : s.get (.reg r) = some v) (ty : v.ty = .word .boolean)
    (ok : branchAt go forks s tr v y n = true) :
    Sim p w (tr.Runs w.mode x) (.run (machine l s vs),w) := by
  obtain ⟨read,small⟩ := operand_iff.mp (h.operand get ty rfl l)
  let dst := if number (v.read x) = 1 then y else n
  have run : execute p w.mode (machine l s vs) w.memory i =
      .tick (.run (machine l (s.goto dst) vs)) w.memory := by
    simp only [execute,act,read,dst]
    by_cases test : number (v.read x) = 1
    · rw [ite_eq_left test,ite_eq_left test]; rfl
    · have zero := Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ small) test))
      rw [ite_eq_right test,ite_eq_left zero,ite_eq_right test]; rfl
  apply Sim.before (ordinary hit (by rw [act]; rfl) run)
  unfold dst
  unfold branchAt at ok
  split at ok
  · next eq =>
    rw [literal_known eq]
    exact ih (s := s.goto _) h ok
  · cases tr with
    | test c yes no =>
      simp only at ok
      split at ok <;> try contradiction
      next pair =>
        obtain ⟨rfl,_⟩ := pair
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
        have eq : (Tree.test v yes no).Runs w.mode x =
            if number (v.read x) = 1 then (yes ()).Runs w.mode x else (no ()).Runs w.mode x := by
          funext e
          rw [Tree.Runs]; split <;> rfl
        rw [eq]
        split
        · exact ih (s := s.goto y) h left
        · exact ih (s := s.goto n) h right
    | _ => contradiction

theorem accept_sound (ih : Sound p l w go) (h : Fits x s vs)
    (hit : fetch p (site l s) = some i) (act : i.action = row.action)
    (ok : accept l go forks s tr i.origin row = true) :
    Sim p w (tr.Runs w.mode x) (.run (machine l s vs),w) := by
  cases row with
  | literal d n =>
    unfold accept at ok
    dsimp only at ok
    split at ok <;> try contradiction
    next t _ =>
      split at ok <;> try contradiction
      next good =>
        have bound : t.Fits (.word n) := (Ty.scalar_iff good.1).mpr ⟨rfl,good.2⟩
        apply Sim.before (ordinary (s := machine l s vs) hit (by rw [act]; rfl) (m := w.memory)
          (c := .run (BIR.Generic.write (machine l s vs) d n)) ?_)
        · exact ih (h.write (v := .lit t n) (.reg d) none bound) ok
        · simp only [execute,act,Row.action]
  | move k d r take =>
    unfold accept at ok
    dsimp only at ok
    split at ok <;> try contradiction
    next v get =>
      split at ok <;> try contradiction
      next valid =>
        obtain ⟨read,good⟩ := h get
        exact Sim.before (Move.step (s := machine l s vs) (k := k) (v := v) hit act valid.1 read good w)
          (ih (h.write d (if take then some r else none) good) ok)
  | jump j =>
    refine Sim.before (ordinary (s := machine l s vs) hit (by rw [act]; rfl) (m := w.memory)
      (c := .run ((machine l s vs).goto j)) ?_) (ih (s := s.goto j) h ok)
    simp only [execute,act,Row.action]
  | real op d r q =>
    cases tr with
    | real o k a b next =>
      unfold accept at ok
      dsimp only at ok
      split at ok <;> try contradiction
      next checks =>
        obtain ⟨rfl,good,_,u,v,ta,tb,_⟩ := checks
        exact real_step (go := go) ih h hit act good u v ta tb ok
    | _ => contradiction
  | lanes t op d r q z data =>
    cases tr with
    | lanes o u k a b c next =>
      unfold accept at ok
      dsimp only at ok
      split at ok <;> try contradiction
      next checks =>
        obtain ⟨rfl,rfl,good,_,ra,rb,rc,types,_⟩ := checks
        exact lane_step (go := go) ih h hit act good ra rb rc types ok
    | _ => contradiction
  | int op d r q inf =>
    cases tr with
    | int o k a b next =>
      unfold accept at ok
      dsimp only at ok
      split at ok <;> try contradiction
      next checks =>
        obtain ⟨rfl,origin,u,v,ta,tb,_,just⟩ := checks
        rcases just with rfl|safe
        · exact checked_step (go := go) ih h hit act origin u v ta tb ok
        · exact shift_step (go := go) ih h hit act u v ta tb safe ok
    | _ => contradiction
  | array d width rs =>
    cases tr with
    | array o t items next =>
      unfold accept at ok
      dsimp only at ok
      split at ok <;> try contradiction
      next checks =>
        obtain ⟨rfl,_,len,get,types,_⟩ := checks
        obtain ⟨got,good⟩ := h.array l (t := t) len get types
        refine Sim.before (ordinary (s := machine l s vs) hit (by rw [act]; rfl) (m := w.memory)
          (c := .run ((machine l s vs).write (.reg d) (arrayValue x t items))) ?_)
          (ih (h.resume d o good) ok)
        simp only [execute,act,Row.action,got]
    | _ => contradiction
  | branch r y n =>
    unfold accept at ok
    dsimp only at ok
    split at ok <;> try contradiction
    next v read =>
      split at ok <;> try contradiction
      next ty => exact branch_step ih h hit act read ty ok
  | ret r =>
    cases tr with
    | ret v =>
      have read := (h.atReg (of_decide_eq_true ok).1 rfl l).1
      apply terminal (s := machine l s vs) (e := .returned (v.read x)) hit (by rw [act]; rfl)
      have nil : (machine l s vs).saved = [] := rfl
      simp only [execute,act,Row.action,read,nil]
    | _ => contradiction
  | trap k =>
    cases tr with
    | fail o j =>
      obtain ⟨rfl,origin,_⟩ := of_decide_eq_true ok
      apply terminal (s := machine l s vs) (e := fault w.mode o k) hit (by rw [act]; rfl)
      have nil : (machine l s vs).saved = [] := rfl
      by_cases pre : k = 4 <;> cases w.mode <;>
        simp [execute,act,Row.action,terminalExit,origin,pre,nil,fault]
    | _ => contradiction

theorem walk_sound (p l w n) : Sound p l w (walk p l n) := by
  induction n with
  | zero => intro forks s tr x vs _ ok; contradiction
  | succ n ih =>
    intro forks s tr x vs h ok
    simp only [walk] at ok
    split at ok <;> try contradiction
    next i hit =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      next act => exact accept_sound ih h hit act ok

end Oath.Source.Numeric
