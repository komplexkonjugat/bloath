import Oath.Rewrite

namespace Oath
open Term
open BIR.Wire (itemAt)

set_option backward.match.sparseCases false

/- Only an eliminator at the right arity can demand its argument.
   The proof in each successful result rules out a wrong field, index,
   argument order or recursive motive level. -/
def eliminates : Term → Bool
  | con .natElim ⋆ _ ⋆ _ ⋆ _
  | con .vecElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _
  | con .idElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _
  | con .first ⋆ _ ⋆ _ | con .second ⋆ _ ⋆ _
  | con .boolElim ⋆ _ ⋆ _ ⋆ _ | con .boolElim1 ⋆ _ ⋆ _ ⋆ _
  | con .listElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ | con .listElim1 ⋆ _ ⋆ _ ⋆ _ ⋆ _ => true
  | _ => false

def reduce : (f a : Term) → Option {r // Root f a r}
  | con .natElim ⋆ _ ⋆ z ⋆ _, con .zero => some ⟨z,.nz⟩
  | con .natElim ⋆ P ⋆ z ⋆ s, con .succ ⋆ n =>
    some ⟨s ⋆ n ⋆ (con .natElim ⋆ P ⋆ z ⋆ s ⋆ n), .ns⟩
  | con .vecElim ⋆ _ ⋆ _ ⋆ z ⋆ _ ⋆ _, con .nil ⋆ _ => some ⟨z,.vz⟩
  | con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ _, con .cons ⋆ _ ⋆ n ⋆ x ⋆ xs =>
    some ⟨s ⋆ n ⋆ x ⋆ xs ⋆ (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ n ⋆ xs), .vs⟩
  | con .idElim ⋆ _ ⋆ _ ⋆ _ ⋆ d ⋆ _, con .refl ⋆ _ ⋆ _ => some ⟨d,.j⟩
  | con .first ⋆ _ ⋆ _, con .pair ⋆ _ ⋆ _ ⋆ x ⋆ _ => some ⟨x,.fst⟩
  | con .second ⋆ _ ⋆ _, con .pair ⋆ _ ⋆ _ ⋆ _ ⋆ y => some ⟨y,.snd⟩
  | con .boolElim ⋆ _ ⋆ t ⋆ _, con .yes => some ⟨t,.bt⟩
  | con .boolElim ⋆ _ ⋆ _ ⋆ f, con .no => some ⟨f,.bf⟩
  | con .boolElim1 ⋆ _ ⋆ t ⋆ _, con .yes => some ⟨t,.bt1⟩
  | con .boolElim1 ⋆ _ ⋆ _ ⋆ f, con .no => some ⟨f,.bf1⟩
  | con .listElim ⋆ _ ⋆ _ ⋆ z ⋆ _, con .empty ⋆ _ => some ⟨z,.lz⟩
  | con .listElim ⋆ A ⋆ P ⋆ z ⋆ s, con .link ⋆ _ ⋆ x ⋆ xs =>
    some ⟨s ⋆ x ⋆ xs ⋆ (con .listElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs), .ls⟩
  | con .listElim1 ⋆ _ ⋆ _ ⋆ z ⋆ _, con .empty ⋆ _ => some ⟨z,.lz1⟩
  | con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s, con .link ⋆ _ ⋆ x ⋆ xs =>
    some ⟨s ⋆ x ⋆ xs ⋆ (con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs), .ls1⟩
  | _, _ => none

theorem Red.app (h : Red D f g) (p : Red D a b) : Red D (f ⋆ a) (g ⋆ b) :=
  (h.map (f := (· ⋆ a)) (fun s => Par.app s (.refl _))).trans
    (p.map (f := (g ⋆ ·)) (fun s => Par.app (.refl _) s))

theorem Red.conv (h : Red D a b) : Conv D a b := ⟨_,h,.refl⟩

theorem Red.betaMany {xs : List Term}
    (h : Red D f (sub (pushMany xs) (lam A b))) (x : Term) :
    Red D (f ⋆ x) (sub (pushMany (x :: xs)) b) := by
  rw [sub] at h
  rw [pushMany, ← inst_up]
  exact (h.app .refl).step (.root .beta)

/- Only an exposed lambda can cross a callee boundary with arguments
   pending. A scrutinee is always forced in a separate run of the traversal
   sharing the same fuel. -/
private def weakSpine (E : Env) (v : Valid E) : Nat → (t : Term) → Run (Batch (Red (defs E) t))
  | 0, _ => failure
  | d+1, .glob i => do
    tick
    match e : itemAt E i with
    | none => failure
    | some b =>
      if h : b.transparent then
        let u ← weakSpine E v d b.body
        have p : defs E i = some b.body := by simp [defs, e, h]
        return ⟨u.term, u.args, (Red.step .refl (.delta p (v.closed e).2)).trans u.valid⟩
      else return .ready (glob i) .refl
  | d+1, .app f x => do
    tick
    let g ← weakSpine E v d f
    match h : g.term with
    | .lam A b =>
      have r : Red (defs E) f (sub (pushMany g.args) (lam A b)) := h ▸ g.valid
      have s := r.betaMany x
      if let .lam .. := b then
        -- Charge the next head just as in the recursive call below.
        guard (d != 0)
        tick
        return ⟨b, x :: g.args, s⟩
      let u ← substituteMany b (x :: g.args)
      let w ← weakSpine E v d u.val
      have p : Red (defs E) (f ⋆ x) u.val := u.property.symm ▸ s
      return ⟨w.term, w.args, p.trans w.valid⟩
    | _ =>
      let a ← g.finish
      if eliminates a.val then
        let y ← (← weakSpine E v d x).finish
        if let some r := reduce a.val y.val then
          let w ← weakSpine E v d r.val
          return ⟨w.term, w.args, ((a.property.app y.property).step (.root r.property)).trans w.valid⟩
      return .ready (a.val ⋆ x) (a.property.app .refl)
  | _+1, t => tick *> pure (.ready t .refl)

def weak (E : Env) (v : Valid E) (d : Nat) (t : Term) : Checked (Red (defs E) t) := do
  (← weakSpine E v d t).finish

/- The literal kernel reductions above are pinned, including the transitive
   definitions of their fuel equations. Executable Replay needs two extra
   observations: the counter at a refusal and the difference between a
   tail step and a nested call. Keep the very same judgments and return
   their derivations on success. There is no retry with fresh fuel. -/
namespace ReplayCheck

inductive Reason where
  | fuel | depth | mismatch | malformed
  deriving BEq

structure Stop where
  reason : Reason
  stage : String
  remaining : Nat

abbrev Eval := StateT Nat (Except Stop)

def refuse (reason : Reason) (stage : String) : Eval α :=
  fun gas => .error ⟨reason,stage,gas⟩

def spend (stage : String) : Eval Unit
  | 0 => .error ⟨.fuel,stage,0⟩
  | n+1 => .ok ((),n)

-- As in rewrite, a replacement under a binder makes a nested lift.
-- Thread the same counter through it and report the first failing edge.
private def editAt : Nat → (e : Edit) → (cut : Nat) → (t : Term) →
    Eval {u // u = sub (action e cut) t}
  | 0, _, _, _ => refuse .depth "rewrite"
  | _+1, _, _, .con c => spend "rewrite" *> pure ⟨con c,rfl⟩
  | _+1, _, _, .glob i => spend "rewrite" *> pure ⟨glob i,rfl⟩
  | _+1, _, _, .univ i => spend "rewrite" *> pure ⟨univ i,rfl⟩
  | _+1, .lift n, cut, .var i => spend "rewrite" *> pure ⟨action (.lift n) cut i,rfl⟩
  | d+1, .replace xs, cut, .var i => do
    spend "rewrite"
    if h : i < cut then return ⟨var i,by simp [sub,action,h]⟩
    else match p : pick xs (i-cut) with
    | .inl j => return ⟨var (j+cut),by simp [sub,action,h,p]⟩
    | .inr x =>
      if k : cut = 0 then return ⟨x,by simp [sub,action,h,p]; rw [k,shift_zero]⟩
      let u ← editAt d (.lift cut) 0 x
      return ⟨u.val,by simp [sub,action,h,p,u.property,action_lift]⟩
  | d+1, e, cut, .app f x => do
    spend "rewrite"
    let a ← editAt d e cut f
    let b ← editAt d e cut x
    return ⟨a.val ⋆ b.val,by rw [sub,a.property,b.property]⟩
  | d+1, e, cut, .pi A B => do
    spend "rewrite"
    let a ← editAt d e cut A
    let b ← editAt d e (cut+1) B
    return ⟨pi a.val b.val,by rw [sub,a.property,b.property,action_up]⟩
  | d+1, e, cut, .lam A b => do
    spend "rewrite"
    let a ← editAt d e cut A
    let t ← editAt d e (cut+1) b
    return ⟨lam a.val t.val,by rw [sub,a.property,t.property,action_up]⟩

def edit (e : Edit) := editAt maxDepth e 0

def substArgs (t : Term) : (xs : List Term) → Eval {u // u = sub (pushMany xs) t}
  | [] => pure ⟨t,by simp [pushMany]⟩
  | x :: xs => do
    let r ← edit (.replace (x :: xs)) t
    return ⟨r.val,by rw [r.property,action_replace]⟩

def finish {P : Term → Prop} (b : Batch P) : Eval {u // P u} := do
  let u ← substArgs b.term b.args
  return ⟨u.val,u.property.symm ▸ b.valid⟩

inductive Head (D : Defs) (t : Term) where
  | done (b : Batch (Red D t))
  | again (u : Term) (step : Red D t u)

/-- Every visit costs a tick. Carry the derivation forward so a chain of
    contractions is a tail loop. Only the callee and a demanded scrutinee
    enter a nested head traversal. -/
def drive {D : Defs} (next : (t : Term) → Eval (Head D t)) (start : Term) :
    (t : Term) → Red D start t → Nat → Except Stop (Batch (Red D start) × Nat)
  | _, _, 0 => .error ⟨.fuel,"weak",0⟩
  | t, h, n+1 =>
    match next t n with
    | .error e => .error e
    | .ok (step,left) =>
      if _le : left ≤ n then
        match step with
        | .done b => .ok (⟨b.term,b.args,h.trans b.valid⟩,left)
        | .again u p => drive next start u (h.trans p) left
      else .error ⟨.malformed,"counter",n⟩
termination_by _ _ gas => gas
decreasing_by exact Nat.lt_succ_of_le _le

private theorem drive_sound {D : Defs} {next : (t : Term) → Eval (Head D t)}
    {start t : Term} {h : Red D start t} {b left}
    (ok : drive next start t h gas = .ok (b,left)) :
    left < gas ∧ Red D start (sub (pushMany b.args) b.term) := by
  refine ⟨?_,b.valid⟩
  cases gas with
  | zero => rw [drive] at ok; contradiction
  | succ n =>
    rw [drive] at ok
    split at ok
    · contradiction
    split at ok
    · rename_i le
      split at ok
      · cases ok; exact Nat.lt_succ_of_le le
      · exact Nat.lt_trans (drive_sound ok).1 (Nat.lt_succ_of_le le)
    · contradiction
termination_by gas
decreasing_by subst gas; exact Nat.lt_succ_of_le (by assumption)

-- Abstract over lookup and primitive selection. Even for an arbitrary
-- selection strategy each successful contraction must supply its proof.
structure Rules (D : Defs) where
  lookup : (i : Nat) → Eval (Head D (glob i))
  demand : Term → Bool
  contract : (f a : Term) → Option {r // Root f a r}

private def visit {D : Defs} (rules : Rules D)
    (child : (t : Term) → Eval (Batch (Red D t))) : (t : Term) → Eval (Head D t)
  | .glob i => rules.lookup i
  | .app f x => do
    let g ← child f
    match h : g.term with
    | .lam A b =>
      have r : Red D f (sub (pushMany g.args) (lam A b)) := h ▸ g.valid
      have s := r.betaMany x
      if let .lam .. := b then
        spend "weak"
        return .done ⟨b,x :: g.args,s⟩
      let u ← substArgs b (x :: g.args)
      return .again u.val (u.property.symm ▸ s)
    | _ =>
      let a ← finish g
      if rules.demand a.val then
        let y ← finish (← child x)
        if let some r := rules.contract a.val y.val then
          return .again r.val ((a.property.app y.property).step (.root r.property))
      return .done (.ready (a.val ⋆ x) (a.property.app .refl))
  | t => pure (.done (.ready t .refl))

def spine {D : Defs} (rules : Rules D) : Nat → (t : Term) → Eval (Batch (Red D t))
  | 0, _ => refuse .depth "weak"
  | d+1, t => drive (visit rules (spine rules d)) t t .refl

theorem spine_sound {D : Defs} {rules : Rules D} {t : Term} {b left}
    (ok : spine rules depth t gas = .ok (b,left)) :
    left < gas ∧ Red D t (sub (pushMany b.args) b.term) := by
  cases depth with
  | zero => contradiction
  | succ d => exact drive_sound (next := visit rules (spine rules d)) (h := Red.refl) ok

private def lookup (E : Env) (v : Valid E) (i : Nat) : Eval (Head (defs E) (glob i)) := do
  match e : itemAt E i with
  | none => refuse .malformed "global"
  | some b =>
    if h : b.transparent then
      have p : defs E i = some b.body := by simp [defs,e,h]
      return .again b.body (.step .refl (.delta p (v.closed e).2))
    return .done (.ready (glob i) .refl)

def head (E : Env) (v : Valid E) (t : Term) : Eval {u // Red (defs E) t u} := do
  finish (← spine ⟨lookup E v,eliminates,reduce⟩ maxDepth t)

end ReplayCheck
end Oath
