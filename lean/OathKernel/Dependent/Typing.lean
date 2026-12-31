import Oath.Graph

/- The fixed signature, variables, syntax, parallel reduction, conversion,
   substitution and binding records are shared. State the typing rules
   with structural lookup: Lean's default List indexing instance also
   carries a partial lookup whose dependencies include classical choice. -/
namespace OathKernel.Dependent
open Oath Oath.Term

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

def nth {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => nth xs n

theorem nth_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : nth xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> contradiction
  | cons y ys ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih h)

theorem nth_snoc {α : Type} {xs : List α} {i : Nat} {x y : α}
    (h : nth (xs ++ [y]) i = some x) : nth xs i = some x ∨ x = y := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => exact .inr (Option.some.inj h).symm
    | succ i => cases i <;> contradiction
  | cons z zs ih =>
    cases i with
    | zero => exact .inl h
    | succ i => exact ih h

def equations (E : Oath.Env) : Defs := fun i =>
  (nth E i).bind fun b => if b.transparent then some b.body else none

inductive Ty (E : Oath.Env) : Ctx → Term → Term → Prop where
  | var : nth Γ i = some A → Ty E Γ (var i) (shift (i+1) A)
  | con : Ty E Γ (con c) (signature c)
  | glob : nth E i = some b → Closed b.ty → Ty E Γ (glob i) b.ty
  | univ : Ty E Γ (univ i) (univ (i+1))
  | pi : Ty E Γ A (univ i) → Ty E (A::Γ) B (univ j) → Ty E Γ (pi A B) (univ (max i j))
  | lam : Ty E Γ A (univ i) → Ty E (A::Γ) t B → Ty E Γ (lam A t) (pi A B)
  | app : Ty E Γ f (pi A B) → Ty E Γ x A → Ty E Γ (f ⋆ x) (inst B x)
  | conv : Ty E Γ t A → Conv (equations E) A B → Ty E Γ t B

def Checks (E : Oath.Env) (t A : Term) := (∃ i, Ty E [] A (univ i)) ∧ Ty E [] t A

inductive PrefixOK : Oath.Env → Prop where
  | start : PrefixOK []
  | extend : PrefixOK E → Checks E b.body b.ty → PrefixOK (E ++ [b])

variable {E : Oath.Env} {Γ : Ctx} {i : Nat} {b : Binding}

theorem Ty.scope (h : Ty E Γ t A) : inScope Γ.length E.length t = true := by
  induction h with
  | var e | glob e _ => exact decide_eq_true (nth_lt e)
  | _ => simp [inScope, *] at *

theorem PrefixOK.closed (v : PrefixOK E) (get : nth E i = some b) :
    Closed b.ty ∧ Closed b.body := by
  induction v with
  | start => cases i <;> contradiction
  | extend _ c ih =>
    rcases nth_snoc get with old|rfl
    · exact ih old
    obtain ⟨⟨_,a⟩,t⟩ := c
    exact ⟨Term.closed a.scope,Term.closed t.scope⟩

theorem Ty.appMany {xs : List Term}
    (h : Ty E Γ f (sub (pushMany xs) (Term.pi A B))) (a : Ty E Γ x (sub (pushMany xs) A)) :
    Ty E Γ (f ⋆ x) (sub (pushMany (x :: xs)) B) := by
  rw [sub] at h
  rw [pushMany, ← inst_up]
  exact h.app a

theorem definition_meaning (v : PrefixOK E) (get : nth E i = some b)
    (visible : b.transparent = true) : Par (equations E) (.glob i) b.body :=
  .delta (by simp [equations,get,visible]) (v.closed get).2

theorem opaque_hidden (get : nth E i = some b) (hidden : b.transparent = false) :
    equations E i = none := by simp [equations,get,hidden]

end OathKernel.Dependent
