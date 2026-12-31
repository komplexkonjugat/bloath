import Oath.BIR.Generic.ImmutableArguments

/- A scalar dependency supplies two relocated roots and a transparent
   function. Recover its body at the actual definition id. The same
   closed certificate serves both the scalar contract and the suspended
   Library caller, including the return destination and saved frames. -/
namespace Oath.BIR.Generic.Immutable
open Term Model
set_option backward.match.sparseCases false

def meanContract (q : Helper) : Scalar.Contract :=
  { name := q.name, params := [.u32,.u32], result := .u32,
    pre := {value := .lt (.input 0) (.input 1)}, post := .mean,
    witness := [0,1], wide := true }

def leaf (p : Image) (id : Nat) (q : Helper) : Option Scalar.Path := do
  let l := q.layout id
  let (t,_) ← Recursion.walk p.code [(id,l)] none false .u32 128 128 (Recursion.initial l)
  Recursion.close t

def pair (a b : α) (z : α) := Recursion.extend a b (fun _ => z)

def leafCode (t : Scalar.Path) :=
  lam N (lam N (Scalar.render .contract (.compact 32) (pair ♯1 ♯0 Z) t))

def leafRun (t : Scalar.Path) : Oracle := fun i j => Scalar.observe .contract (pair i j 0) t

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

theorem pair_repr (hx : x < 2^32) (hy : y < 2^32) :
    Scalar.Represents [.u32,.u32] (pair x y 0) := by
  constructor
  · intro j t get
    cases j with
    | zero => cases get; exact hx
    | succ j =>
      cases j with
      | zero => cases get; exact hy
      | succ => contradiction
  · intro j bound
    cases j with
    | zero => contradiction
    | succ j => cases j <;> first | rfl | exact False.elim (Nat.not_succ_le_self 1 bound)

theorem leaf_implements {id : Nat} (linked : leaf p id q = some t) :
    Implements p (some id) (leafRun t) := by
  rintro _ eq x y n hx hy _ success u w d e cont
  cases eq
  obtain ⟨⟨path,_⟩,walk,closed⟩ := Option.bind_eq_some_iff.mp linked
  let l := q.layout id
  let tail : Recursion.Tail := ⟨u.id,u.frame,d⟩::u.saved
  let args := pair x y 0
  have valid : Recursion.Valid args (Recursion.initial l) :=
    (Recursion.initial_valid (l := l) (pair_repr hx hy).1).1
  have startEq : Recursion.realize args tail (Recursion.initial l) =
      enter u d id (operands x y) := by
    simp only [Recursion.realize,Recursion.initial,Recursion.mapFrame,Scalar.initial,l,Helper.layout,
      List.map_nil,List.nil_append,enter,tail]
    congr 2
    funext j
    cases j with
    | reg => rfl
    | slot j => cases j with
      | zero => rfl
      | succ j => cases j <;> rfl
  rw [← startEq]
  apply Recursion.walk_sound (w := {w with memory := w.memory.enter}) (tail := tail)
    (more := fun _ => .fault) walk valid (fun _ bad => nomatch bad)
  have same (mode : Mode) : Scalar.observe .contract args t = .returned n →
      Scalar.observe mode args t = .returned n := by
    clear success walk closed linked
    induction t with
    | returned => exact fun h => h
    | trap => simp only [Scalar.observe]; split <;> nofun
    | guard _ _ _ ih => simp only [Scalar.observe]; split <;> first | exact ih | nofun
    | branch _ _ _ _ ih jh => simp only [Scalar.observe]; split <;> assumption
    | enter _ e | resume _ e => nomatch e
  have ret := same w.mode success
  rw [← Recursion.close_sound (more := fun _ => .fault) closed] at ret
  change Recursion.After _ _ _ _ _ (Recursion.observe w.mode false args (fun _ => .fault) path)
  cases answer : Recursion.observe w.mode false args (fun _ => .fault) path <;> rw [answer] at ret
  · cases ret; exact cont
  all_goals contradiction

inductive Callee where
  | absent
  | linked (target : Nat) (helper : Helper) (path : Scalar.Path) (slot : Nat)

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

def Selected (p : Image) : Callee → Prop
  | .absent => p.leaves = []
  | .linked j q t _ => p.leaves = [(j,q)] ∧ leaf p j q = some t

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

def id : Callee → Option Nat
  | .absent => none
  | .linked j .. => some j

def code : Callee → Term
  | .absent => lam N (lam N (glob 97))
  | .linked _ _ _ i => glob i

theorem closed (c : Callee) : Closed c.code := by intro σ; cases c <;> rfl

def run : Callee → Oracle
  | .absent => fun _ _ => .fault
  | .linked _ _ t _ => leafRun t

def validate (m : Module) : Callee → Bool
  | .absent => true
  | .linked _ q t i =>
    let r := (meanContract q).roots t
    decide (bodyAt m i = some (leafCode t) ∧ rootAt m (i-2) = some r.entry ∧
      rootAt m (i-1) = some r.live)

def Verified (p : Image) : Callee → Prop
  | .absent => p.leaves = []
  | .linked j q t _ => p.leaves = [(j,q)] ∧ ∀ x y, x < 2^32 → y < 2^32 →
      let a := leafRun t x y
      (x < y → ∃ n, a = .returned n ∧ Mean x y n) ∧
      (y ≤ x → a = .denied) ∧
      ∀ e, Scalar.Answers a e → Execution p.code (Scalar.start (q.layout j) (pair x y 0) .contract) e

theorem covered (v : Verified p (.linked j q t i)) (hx : x < 2^32) (hy : y < 2^32)
    (lt : x < y) : ∃ n, Execution p.code (Scalar.start (q.layout j) (pair x y 0) .contract)
      (.returned (.word n)) ∧ Mean x y n := by
  obtain ⟨yes,_,exec⟩ := v.2 x y hx hy
  obtain ⟨n,ret,mean⟩ := yes lt
  exact ⟨n,exec _ (by rw [ret]; rfl),mean⟩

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
