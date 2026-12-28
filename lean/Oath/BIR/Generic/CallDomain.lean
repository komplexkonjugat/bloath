import Oath.BIR.Generic.CallSide

/- The endpoint reader only crosses branches. Stop at any guard, call
   or loop cut, even if execution could reach a requires trap later. -/
namespace Oath.BIR.Reference

structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Interval.inside (d : Interval) (x : Nat) := decide (d.lo ≤ x) && decide (x ≤ d.hi)

structure Request where
  reference : List Nat
  implementation : List Nat
  input : Ty
  result : Ty
  interval : Interval
  witness : Nat

open Term in
def Interval.code (d : Interval) (a : Term) :=
  glob 16 ⋆ lessEq (compact d.lo) a ⋆ lessEq a (compact d.hi)

end Oath.BIR.Reference

namespace Oath.BIR.Generic.Recursion
open Scalar Reference
set_option backward.match.sparseCases false

inductive Endpoint where
  | low (n : Nat)
  | high (n : Nat)
  | skip
  | other

namespace Endpoint
def scalar : Pred → Endpoint
  | .le (.lit n) (.input 0) => .low n
  | .le (.input 0) (.lit n) => .high n
  | .lit false => .skip
  | _ => .other

def loop : Loops.Cond → Endpoint
  | .scalar (.le (.input 0) (.input 1)) (.lit n) (.input 0)
  | .scalar (.le (.lit n) (.input 0)) (.input 0) _ => .low n
  | .scalar (.le (.input 0) (.lit n)) (.input 0) _
  | .scalar (.le (.input 1) (.input 0)) (.lit n) (.input 0) => .high n
  | .scalar (.lit false) _ _ => .skip
  | _ => .other

def eval (x : Nat) : Endpoint → Option Bool
  | .low n => some (decide (n ≤ x))
  | .high n => some (decide (x ≤ n))
  | .skip => some false
  | .other => none

theorem scalar_eval (ok : (scalar c).eval x = some v) : c.eval (Bounded.inputs x) = v := by
  unfold scalar at ok
  split at ok <;> first | exact Option.some.inj ok | contradiction

theorem loop_eval (ok : (loop c).eval x = some v) : c.eval (Bounded.inputs x) emptyValues = v := by
  unfold loop at ok
  split at ok <;> first | exact Option.some.inj ok | contradiction
end Endpoint

inductive Prefix where
  | branch (c : Endpoint) (yes no : Prefix)
  | denied
  | other

namespace Prefix
def read (project : α → Endpoint) : Certificate α β γ → Prefix
  | .trap _ 4 _ true => .denied
  | .branch _ c t f => .branch (project c) (read project t) (read project f)
  | _ => .other

def refuses (x : Nat) : Prefix → Bool
  | .denied => true
  | .other => false
  | .branch c t f => match c.eval x with
    | some true => t.refuses x
    | some false => f.refuses x
    | none => false

theorem branch_refuses (h : (branch c t f).refuses x = true) :
    ∃ b, c.eval x = some b ∧ (if b then t else f).refuses x = true := by
  rw [refuses] at h
  split at h
  · exact ⟨true,by assumption,h⟩
  · exact ⟨false,by assumption,h⟩
  · contradiction

def denial : Prefix → Bool
  | .denied | .branch .skip _ .denied => true
  | _ => false

theorem denial_sound (ok : denial t = true) : t.refuses x = true := by
  unfold denial at ok; split at ok <;> first | rfl | contradiction

def upper (d : Interval) : Prefix → Bool
  | .branch (.high n) _ no => decide (n = d.hi) && no.denial
  | _ => false

def accepts (d : Interval) (ty : Ty) (t : Prefix) :=
  let full := decide (d.hi + 1 = 2^ty.bits)
  (decide (ty ≠ .i64 ∧ d.lo = 0) && (full || t.upper d)) ||
    match t with
    | .branch (.low n) yes no => decide (n = d.lo) && no.denial && (full || yes.upper d)
    | _ => false

theorem above (ok : upper d t = true) (bad : ¬ x ≤ d.hi) : t.refuses x = true := by
  unfold upper at ok
  split at ok
  · obtain ⟨same,deny⟩ := Bool.and_eq_true_iff.mp ok
    simp only [refuses,Endpoint.eval,of_decide_eq_true same,decide_eq_false bad]
    exact denial_sound deny
  · contradiction

theorem outside (ok : accepts d ty t = true) (repr : x < 2^ty.bits) (out : d.inside x = false) :
    t.refuses x = true := by
  have high {u : Prefix} (lo : d.lo ≤ x)
      (rest : (decide (d.hi + 1 = 2^ty.bits) || u.upper d) = true) : u.refuses x = true := by
    have bad : ¬ x ≤ d.hi := by
      intro hi
      rw [Interval.inside,decide_eq_true lo,decide_eq_true hi] at out
      contradiction
    rcases Bool.or_eq_true_iff.mp rest with full | test
    · rw [← of_decide_eq_true full] at repr
      exact False.elim (bad (Nat.le_of_lt_succ repr))
    · exact above test bad
  rcases Bool.or_eq_true_iff.mp ok with hi | lo
  · obtain ⟨z,rest⟩ := Bool.and_eq_true_iff.mp hi
    exact high ((of_decide_eq_true z).2.symm ▸ Nat.zero_le _) rest
  · split at lo
    · obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp lo
      obtain ⟨eq,deny⟩ := Bool.and_eq_true_iff.mp both
      simp only [refuses,Endpoint.eval,of_decide_eq_true eq]
      by_cases good : d.lo ≤ x
      · rw [decide_eq_true good]; exact high good rest
      · rw [decide_eq_false good]; exact denial_sound deny
    · contradiction

theorem scalar {t : Scalar.Path} (deny : (read Endpoint.scalar t).refuses x = true) :
    Scalar.observe .contract (Scalar.Bounded.inputs x) t = .denied := by
  induction t with
  | branch _ _ _ _ ih jh =>
    obtain ⟨b,h,k⟩ := branch_refuses deny
    rw [Scalar.observe,Endpoint.scalar_eval h]
    cases b
    · exact jh k
    · exact ih k
  | trap => unfold read at deny; split at deny <;> first | contradiction | (rename_i eq; cases eq; rfl)
  | _ => contradiction

theorem loop {t : Loops.Path} (deny : (read Endpoint.loop t).refuses x = true) :
    Loops.run .contract (Scalar.Bounded.inputs x) t 0 = .denied := by
  unfold Loops.run
  induction t with
  | branch _ _ _ _ ih jh =>
    obtain ⟨b,h,k⟩ := branch_refuses deny
    rw [Loops.observe,Endpoint.loop_eval h]
    cases b
    · exact jh k
    · exact ih k
  | trap => unfold read at deny; split at deny <;> first | contradiction | (rename_i eq; cases eq; rfl)
  | _ => contradiction

theorem calls {t : Path} (deny : (read Endpoint.scalar t).refuses x = true) :
    observe .contract pair (Scalar.Bounded.inputs x) more t = .denied := by
  induction t with
  | branch _ _ _ _ ih jh =>
    obtain ⟨b,h,k⟩ := branch_refuses deny
    rw [observe,Endpoint.scalar_eval h]
    cases b
    · exact jh k
    · exact ih k
  | trap => unfold read at deny; split at deny <;> first | contradiction | (rename_i eq; cases eq; rfl)
  | _ => contradiction
end Prefix

def Side.prefixOf : Side → Prefix
  | .scalar _ t => Prefix.read Endpoint.scalar t
  | .loop _ t => Prefix.read Endpoint.loop t
  | .calls _ b => Prefix.read Endpoint.scalar b.entry

theorem Side.denies {a : Side} (link : Linked p name budget a)
    (small : InBounds (a.signature.params.map Prod.snd) (Scalar.Bounded.inputs x))
    (bad : a.prefixOf.refuses x = true) :
    Execution p.image.code (Scalar.start a.signature (Scalar.Bounded.inputs x) .contract) .denied := by
  cases a with
  | scalar l t =>
    apply Scalar.reconstruct_sound link.2 small
    rw [Prefix.scalar bad]; rfl
  | loop l t =>
    apply Loops.reconstruct_sound (fuel := 0) link.2 small
    rw [Prefix.loop bad]; rfl
  | calls l b =>
    apply reconstruct_sound (k := 0) link.2 small
    rw [Body.run,Prefix.calls bad]; rfl

end Oath.BIR.Generic.Recursion
