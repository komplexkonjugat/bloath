import Oath.BIR.Generic.Render

/- A direct run can use the same scalar result many times. Sharing a
   serialized node does not share the type check of its occurrences.
   Introduce ordinary applications of typed lambdas, independently in
   each binder scope. The conversion proof works for *any* selection
   and order of intermediates; the reader separately requires the exact
   deterministic selection below. -/
namespace Oath.BIR.Generic.Sharing
open Term
set_option backward.match.sparseCases false

-- Only saturated arithmetic and the closed two-operand word fold from
-- Scalar.Num.code. The step inside the fold has its own local binders.
private def foldHead : Term → Bool
  | con .natElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ => true
  | _ => false

private def value : Term → Bool
  | glob 52 ⋆ _ => true
  | glob i ⋆ _ ⋆ _ => i == 0 || i == 62 || i == 78 || i == 79 || i == 127
  | f ⋆ _ ⋆ _ => foldHead f
  | _ => false

private def domain (t : Term) := if foldHead t then N ⇒' N ⇒' N else N

private def same (a b : Term) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .app f x, .app g y => Quoted.binaryEq app.inj (same f g) fun _ => same x y
    | .pi x y, .pi u v => Quoted.binaryEq pi.inj (same x u) fun _ => same y v
    | .lam x y, .lam u v => Quoted.binaryEq lam.inj (same x u) fun _ => same y v
    | _, _ => inferInstance
termination_by structural a

private def index (t : Term) : List Term → Option Nat
  | [] => none
  | u :: us => if @decide (t = u) (same t u) then some 0 else (index t us).map Nat.succ

private structure Uses where
  order : List Term := []
  reused : List Term := []

-- Visit function before argument, record a result after its operands,
-- and stop at its second use. A repeated parent counts only once when
-- deciding whether one of its own operands needs a binder too.
private def collect : Term → Uses → Uses
  | t@(f ⋆ a), s =>
    let bind := value t || foldHead t
    if bind && (index t s.order).isSome then {s with reused := t :: s.reused}
    else
      let r := if foldHead t then s else collect a (collect f s)
      if bind then {r with order := t :: r.order} else r
  | _, s => s

private def shared (t : Term) :=
  let uses := collect t {}
  uses.order.filter fun u => (index u uses.reused).isSome

-- A region starts at a scalar computation or an application that
-- can share a result between its function and argument. Leave leading
-- guards and return constructors outside an independent computation.
private def containsValue : Term → Bool
  | t@(f ⋆ a) => value t || foldHead t || containsValue f || containsValue a
  | _ => false

private def refer (inside : Term → Term) (xs : List Term) : Term → Term
  | t@(f ⋆ a) =>
    match index t xs with
    | some i => ♯i
    | none => if foldHead t then shift xs.length t else refer inside xs f ⋆ refer inside xs a
  | lam a b => shift xs.length (lam a (inside b))
  | t => shift xs.length t

-- Sink a binding into the argument of an independent stage. The
-- round-trip on the function checks that it ignores the binder being
-- removed. In a chain, each further stage costs just one level.
private def isStage (t : Term) := t matches .lam ..

private def stage (A v : Term) : Term → Term
  | t@(f ⋆ a) =>
    if isStage f && decide (shift 1 (inst f Z) = f) then inst f Z ⋆ stage A v a else lam A t ⋆ v
  | t => lam A t ⋆ v

-- Newest first. Each right-hand side can see only earlier results.
private def close (inside : Term → Term) : List Term → Term → Term
  | [], body => body
  | x :: xs, body => close inside xs (stage (domain x) (refer inside xs x) body)

def compact : Nat → Term → Term
  | 0, t => t
  | d+1, lam a b => lam a (compact d b)
  | d+1, t@(f ⋆ a) =>
    if value t || foldHead t || containsValue f then
      let xs := shared t
      close (compact d) xs (refer (compact d) xs t)
    else compact d f ⋆ compact d a
  | _+1, t => t

private theorem lookup (h : index t xs = some i) : pushMany xs i = t := by
  induction xs generalizing i with
  | nil => contradiction
  | cons u us ih =>
    rw [index] at h
    split at h
    · next eq =>
        cases h
        exact (@of_decide_eq_true _ (same t u) eq).symm
    · obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih found

private theorem unshift (xs : List Term) (t : Term) :
    sub (pushMany xs) (shift xs.length t) = t := by
  have undo (i : Nat) : pushMany xs (i + xs.length) = var i := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  rw [shift,sub_rename,show pushMany xs ∘ (· + xs.length) = var from funext undo,sub_var]

variable {D : Defs} {inside : Term → Term}

private theorem stage_sound (A v t : Term) : Conv D (stage A v t) (inst t v) := by
  induction t with
  | app f a _ ih =>
    rw [stage]
    split
    · next h =>
      have fresh := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      have drop : inst f v = inst f Z := by
        conv => lhs; rw [← fresh,inst_shift]
      change Conv D _ (inst f v ⋆ inst a v)
      rw [drop]
      exact .arg _ ih
    · exact .root .beta
  | _ => exact .root .beta

private theorem refer_sound (ok : ∀ t, Conv D (inside t) t) (xs : List Term) (t : Term) :
    Conv D (sub (pushMany xs) (refer inside xs t)) t := by
  induction t with
  | app f a ih jh =>
    rw [refer]
    split
    · next h => rw [sub,lookup h]
    · split
      · rw [unshift]
      · exact ih.app jh
  | lam a b => rw [refer,unshift]; exact .lam (.refl _) (ok b)
  | _ => change Conv D (sub _ (shift _ _)) _; rw [unshift]

private theorem close_sound (ok : ∀ t, Conv D (inside t) t) (xs : List Term) (body : Term) :
    Conv D (close inside xs body) (sub (pushMany xs) body) := by
  induction xs generalizing body with
  | nil => rw [close,pushMany,sub_var]
  | cons x xs ih =>
    rw [close]
    refine (ih _).trans ?_
    refine ((stage_sound _ _ _).sub _).trans ?_
    rw [sub_inst,pushMany,← inst_up]
    exact Conv.inst (.refl _) (refer_sound ok xs x)

theorem compact_sound (d : Nat) (t : Term) : Conv D (compact d t) t := by
  induction d generalizing t with
  | zero => exact .refl _
  | succ d ih =>
    cases t with
    | lam a b => exact .lam (.refl _) (ih b)
    | app f a =>
      rw [compact]
      split
      · exact (close_sound ih _ _).trans (refer_sound ih _ _)
      · exact (ih f).app (ih a)
    | _ => exact .refl _

end Oath.BIR.Generic.Sharing
