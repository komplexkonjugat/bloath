import Oath.X64.NumericSimulation

namespace Oath.X64.Structural.Numeric
open Oath.BIR.Generic (Wide)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

-- A selector has no authority over the next PC, flags, memory or even
-- inactive vector bits. Plan.Next fixes them independently of the reply.
abbrev Picker := (q : X64.Plan) → {m : Machine // q.Next m}

def usual : Picker := fun q => ⟨q.usual,q.usual_next⟩

-- Ask for a particular payload where permitted. An inapplicable
-- preference uses the usual reply, just like an empty schedule.
def prefer (r : Option Nat) : Picker := fun q =>
  match h : q.answer r with
  | some out => ⟨out,X64.Plan.answer_iff.mpr ⟨_,h⟩⟩
  | none => usual q

theorem complete {q : X64.Plan} : q.Next out ↔ ∃ pick : Picker, (pick q).val = out := by
  constructor
  · intro step
    obtain ⟨r,h⟩ := X64.Plan.answer_iff.mp step
    refine ⟨prefer r,?_⟩
    unfold prefer
    split
    · next eq => exact Option.some.inj (eq.symm.trans h)
    · next eq => rw [eq] at h; contradiction
  · rintro ⟨pick,rfl⟩; exact (pick q).property

-- If every lane is fixed and covers the entire result, there is only
-- one possible register write. Compare digits in base 2^width.
theorem digits {w n a b : Nat} (small : a < 2^(w*n)) (small' : b < 2^(w*n))
    (eq : ∀ i, i < n → laneBits w a i = laneBits w b i) : a = b := by
  induction n generalizing a b with
  | zero =>
    rw [Nat.mul_zero,Nat.pow_zero] at small small'
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small')).symm
  | succ n ih =>
    have lo := eq 0 (Nat.succ_pos _)
    rw [laneBits,laneBits,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.div_one] at lo
    rw [Nat.mul_succ,Nat.pow_add] at small small'
    have hi : a/2^w = b/2^w := by
      apply ih ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr small)
        ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr small')
      intro i lt
      have h := eq (i+1) (Nat.succ_lt_succ lt)
      simp only [laneBits,Nat.mul_succ,Nat.pow_add,Nat.div_div_eq_div_mul] at h ⊢
      rw [Nat.mul_comm (2^w)]
      exact h
    exact (Nat.div_add_mod a (2^w)).symm.trans (by rw [lo,hi,Nat.div_add_mod])

def fixed : X64.Plan → Bool
  | .exact _ => true
  | .produce p =>
    let w := p.format.width
    let n := p.active/w
    decide (p.active = w*n) && (List.range n).all fun i =>
      decide (laneBits w p.usual i ≠ p.format.nan)

theorem unique (h : fixed q = true) (next : q.Next out) : out = q.usual := by
  cases q with
  | exact => exact next
  | produce p =>
    obtain ⟨bits,ok,rfl⟩ := next
    obtain ⟨count,all⟩ := Bool.and_eq_true_iff.mp h
    have len : p.active = p.format.width*(p.active/p.format.width) := of_decide_eq_true count
    have eq : bits = p.usual :=
      digits (len ▸ ok.1) (len ▸ p.usual_allowed.1) fun _ lt =>
        Production.unchanged ok lt (of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_range.mpr lt)))
    rw [eq]; rfl

structure Receipt where
  result : Result
  single : Bool

def last (ctx : Context) (c : Cursor) : Option Receipt := do
  return ⟨← finish ctx c,true⟩

def check (ctx : Context) (bound : Nat) (c : Cursor) (tape : List Picker) : Nat → Option Receipt
  | 0 => last ctx c
  | fuel+1 => do
    if c.machine.core.pc = ctx.image.stop then last ctx c else
      let .ok q := issue c.machine | none
      let d ← update ctx bound c ((tape.headD usual) q).val
      let r ← check ctx bound d tape.tail fuel
      return ⟨r.result,fixed q && r.single⟩

variable {ctx : Context} {c : Cursor} {bound fuel : Nat} {tape : List Picker} {r : Receipt}

structure Replay (ctx : Context) (bound : Nat) (c : Cursor) (r : Result) : Prop where
  path : ∃ n k d, Path (Run ctx) c.machine n r.out ∧ Path (Edge ctx bound) c n d ∧
    Path (Wide ctx.plan.program.code) c.source k d.source ∧ Exit ctx d.source r

private theorem last_ok (h : last ctx c = some r) : Replay ctx bound c r.result := by
  obtain ⟨_,exit,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨eq,stop⟩ := finished exit
  exact ⟨0,0,c,by dsimp only; rw [eq]; exact .nil,.nil,.nil,stop⟩

theorem checked (ok : check ctx bound c tape fuel = some r) : Replay ctx bound c r.result := by
  induction fuel generalizing c r tape with
  | zero => exact last_ok ok
  | succ n ih =>
    rw [check] at ok
    split at ok
    · exact last_ok ok
    · next live =>
      split at ok
      · next q issued =>
        obtain ⟨d,upd,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
        cases ok
        obtain ⟨eq,trans⟩ := updated upd
        have step : Step c.machine d.machine := ⟨q,issued,by rw [eq]; exact ((tape.headD usual) q).property⟩
        have edge : Edge ctx bound c d := ⟨step,by rw [eq]; exact upd⟩
        obtain ⟨len,_,_,target,path,src,exit⟩ := (ih rest).path
        refine ⟨?_⟩
        refine ⟨1+len,?_⟩
        rcases trans.source with ⟨same,_⟩ | ⟨first,_⟩
        · rw [same] at src
          exact ⟨_,_,Ground.join (.more .nil ⟨live,step⟩) target,Ground.join (.more .nil edge) path,src,exit⟩
        · exact ⟨_,_,Ground.join (.more .nil ⟨live,step⟩) target,Ground.join (.more .nil edge) path,
            Ground.join (.more .nil first) src,exit⟩
      · contradiction

-- Quantification over schedules is essential when a quiet payload can
-- be observed by a later bitcast. A single run discharges this condition
-- automatically only when every issued plan was proved single-valued.
def Covered (ctx : Context) (bound : Nat) (c : Cursor) (fuel : Nat) :=
  ∀ tape, (check ctx bound c tape fuel).isSome = true

theorem single (ok : check ctx bound c tape fuel = some r) (one : r.single = true) :
    ∀ other, check ctx bound c other fuel = some r := by
  induction fuel generalizing c tape r with
  | zero => exact fun _ => ok
  | succ n ih =>
    intro other
    rw [check] at ok ⊢
    split
    · next halt => rw [ite_eq_left halt] at ok; exact ok
    · next live =>
      rw [ite_eq_right live] at ok
      cases issueEq : issue c.machine with
      | error => rw [issueEq] at ok; contradiction
      | ok q =>
        rw [issueEq] at ok
        obtain ⟨_,upd,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
        cases ok
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp one
        have same := (unique head ((other.headD usual) q).property).trans
          (unique head ((tape.headD usual) q).property).symm
        dsimp only
        rw [same,upd]
        exact Option.bind_eq_some_iff.mpr ⟨_,rfl,Option.bind_eq_some_iff.mpr ⟨_,ih rest tail _,rfl⟩⟩

theorem covers (ok : check ctx bound c tape fuel = some r) (one : r.single = true) :
    Covered ctx bound c fuel := fun other => Option.isSome_iff_exists.mpr ⟨_,single ok one other⟩

def Post (ctx : Context) (c : Cursor) (out : Machine) :=
  ∃ k i r, Path (Wide ctx.plan.program.code) c.source k i ∧ r.out = out ∧ Exit ctx i r

private theorem final (ok : last ctx c = some r) :
    Safe ctx bound c ∧ Eventually (must Step) (Post ctx c) c.machine := by
  obtain ⟨_,stop,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨eq,exit⟩ := finished stop
  refine ⟨?_,.done _ ⟨0,_,_,.nil,eq,exit⟩⟩
  apply invariant (inv := fun d => d = c) rfl
  · rintro _ rfl; exact .inl ⟨_,stop⟩
  · rintro _ _ rfl edge
    exact False.elim ((transition edge).live (eq ▸ exit.pc))

private theorem strengthen {P Q : Machine → Prop} (post : ∀ m, P m → Q m)
    (run : Eventually (must Step) P m) : Eventually (must Step) Q m := by
  induction run with
  | done _ hit => exact .done _ (post _ hit)
  | step t p move _ recur => exact .step t p move recur

theorem universal (h : Covered ctx bound c fuel) :
    Safe ctx bound c ∧ Eventually (must Step) (Post ctx c) c.machine := by
  induction fuel generalizing c with
  | zero =>
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (h [])
    exact final ok
  | succ n ih =>
    obtain ⟨_,first⟩ := Option.isSome_iff_exists.mp (h [])
    rw [check] at first
    split at first
    · exact final first
    · next live =>
      split at first
      · next q issuedEq =>
        have all (out) (step : Step c.machine out) :
            ∃ d, d.machine = out ∧ Edge ctx bound c d ∧ Covered ctx bound d n := by
          obtain ⟨pick,eq⟩ := complete.mp ((issued issuedEq).2 _ step)
          have next (xs : List Picker) := h (pick::xs)
          simp only [check,ite_eq_right live,issuedEq,List.headD_cons,eq,List.tail_cons] at next
          cases upd : update ctx bound c out with
          | none => have bad := next []; rw [upd] at bad; contradiction
          | some d =>
            have same := (updated upd).1
            refine ⟨d,same,⟨same.symm ▸ step,by rw [same]; exact upd⟩,?_⟩
            intro xs
            obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (next xs)
            rw [upd] at ok
            obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
            cases same
            obtain ⟨_,run,_⟩ := Option.bind_eq_some_iff.mp ok
            exact Option.isSome_iff_exists.mpr ⟨_,run⟩
        refine ⟨?_,.step _ (Step c.machine) ⟨(issued issuedEq).1,fun _ h => h⟩ ?_⟩
        · intro _ _ path
          rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,rest⟩
          · obtain ⟨y,step⟩ := (issued issuedEq).1
            refine .inr ⟨⟨y,live,step⟩,?_⟩
            intro out move
            obtain ⟨_,rfl,e,_⟩ := all out move.2
            exact Option.isSome_iff_exists.mpr ⟨_,e.2⟩
          · obtain ⟨d,eq,e,covered⟩ := all _ edge.1
            have same := e.2
            rw [eq,edge.2] at same
            cases Option.some.inj same
            exact (ih covered).1 _ _ rest
        · intro out step
          obtain ⟨d,rfl,edge,covered⟩ := all out step
          have target := (ih covered).2
          have post (m) (ok : Post ctx d m) : Post ctx c m := by
            obtain ⟨_,_,_,src,eq,exit⟩ := ok
            rcases (transition edge).source with ⟨same,_⟩|⟨move,_⟩
            · rw [same] at src; exact ⟨_,_,_,src,eq,exit⟩
            · exact ⟨_,_,_,Ground.join (.more .nil move) src,eq,exit⟩
          exact strengthen post target
      · contradiction

end Oath.X64.Structural.Numeric
