import Oath.BIR.Generic.ImmutableArguments
import Oath.BIR.Generic.ImmutableExecution

/- A scalar dependency supplies two relocated roots and a transparent
   function. Check them against the path recovered from the caller's image. -/
namespace Oath.BIR.Generic.Immutable
open Term Model
set_option backward.match.sparseCases false

def meanContract (q : Helper) : Scalar.Contract :=
  { name := q.name, params := [.u32,.u32], result := .u32,
    pre := {value := .lt (.input 0) (.input 1)}, post := .mean,
    witness := [0,1], wide := true }

def leafCode (t : Scalar.Path) :=
  lam N (lam N (Scalar.render .contract (.compact 32) (pair ♯1 ♯0 Z) t))

theorem leaf_denotes (l : Pins D) (defn : Red D f (leafCode t)) :
    Computes D f (leafRun t) := by
  intro a b i j x y
  refine ((Conv.arg _ x).app y).trans ((two defn _ _).conv.trans ?_)
  rw [Scalar.sub_render]
  apply Scalar.render_denotes l.base (l.support 32)
  intro k
  cases k with
  | zero => exact .refl _
  | succ k => cases k <;> exact .refl _

namespace Callee

def select (p : Image) (g : Graph) (root : Nat) : Option Callee := do
  match p.leaves with
  | [] => return .absent
  | [(target,q)] =>
    let t ← leaf p target q
    let [_,_,i] := (← V31.nth g root).deps | none
    let part ← V31.nth g i
    guard (part.deps = [0] ∧ (part.spec.length = 3 ∨ part.spec.length = 4))
    return .linked target q t (Graph.start g i + part.spec.length - 1)
  | _ => none

theorem selected (ok : select p g root = some c) : Selected p c := by
  unfold select at ok
  split at ok
  · cases ok; assumption
  · next target q leaves =>
    obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact ⟨leaves,read⟩
    · contradiction
  · contradiction

def code : Callee → Term
  | .absent => lam N (lam N (glob 97))
  | .linked _ _ _ i => glob i

theorem closed (c : Callee) : Closed c.code := by intro σ; cases c <;> rfl

def validate (m : Module) : Callee → Bool
  | .absent => true
  | .linked _ q t i =>
    let r := (meanContract q).roots t
    decide (bodyAt m i = some (leafCode t) ∧ rootAt m (i-2) = some r.entry ∧
      rootAt m (i-1) = some r.live)

theorem sound (h : Checked m D) (l : Pins D) (sel : Selected p c) (ok : validate m c = true) :
    Verified p c ∧ Computes D c.code c.run ∧ Implements p c.id c.run := by
  cases c with
  | absent =>
    refine ⟨sel,?_,by intro i; nofun⟩
    intro a b _ _ _ _
    exact (two (Red.refl (a := code absent)) a b).conv.trans (l.base .fault).conv
  | linked j q t i =>
    obtain ⟨lookup,read⟩ := sel
    obtain ⟨body,entry,_⟩ := of_decide_eq_true ok
    refine ⟨⟨lookup,?_⟩,leaf_denotes l (h.body body),leaf_implements read⟩
    intro x y hx hy
    let args := pair x y 0
    let c := meanContract q
    obtain ⟨_,proof⟩ := Scalar.instantiate h l.base (c.goal_sub t) (h.root entry)
      (pair_repr hx hy)
    have nums (i) : Denotes D (numeral (args i)) (args i) := .refl _
    have dom := c.pre.value.denotes l.base (l.support 32) nums
    have result := Scalar.render_denotes (mode := .contract) l.base (l.support 32) nums t
    obtain ⟨normal,denied,post⟩ := Scalar.correct h l.base proof dom result
    change (leafRun t x y).normal = decide (x < y) at normal
    change (leafRun t x y).excluded = !decide (x < y) at denied
    refine ⟨?_,?_,?_⟩
    · intro lt
      obtain ⟨_,mean⟩ := post (decide_eq_true lt)
      refine ⟨(leafRun t x y).value,?_,h.mean l.base mean (.refl _) (.refl _) (.refl _)⟩
      rw [decide_eq_true lt] at normal
      cases r : leafRun t x y <;> rw [r] at normal <;> first | rfl | contradiction
    · intro le
      rw [decide_eq_false (Nat.not_lt.mpr le)] at denied
      cases r : leafRun t x y <;> rw [r] at denied <;> first | rfl | contradiction
    · intro e ans
      obtain ⟨⟨_,_⟩,walk,closed⟩ := Option.bind_eq_some_iff.mp read
      unfold leafRun at ans
      rw [← Recursion.close_sound (more := fun _ => .fault) closed] at ans
      exact Recursion.entry_sound walk rfl (pair_repr hx hy).1 (fun _ bad => nomatch bad) ans

end Callee
end Oath.BIR.Generic.Immutable
