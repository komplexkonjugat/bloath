import Oath.BIR.Generic.CallQuotation

/- The two independently reconstructed families share the relocated
   specification. EqualRuns quantifies two depths, so a different number
   of calls or a different result representation on one side is harmless. -/
namespace Oath.BIR.Generic.Recursion
open Scalar Term Model
set_option backward.match.sparseCases false

structure Comparison where
  left : Scalar.Bounded
  rightName : List Nat
  rightWitness : Nat

namespace Comparison
variable (c : Comparison) {value : Nat → Nat}

def right := {c.left with name := c.rightName, witness := c.rightWitness}

def roles (g : Graph) (calls : Bool) : Option (Nat × Nat) := do
  let last ← g.getLast?
  let libs := if calls then [1,2,3] else [1,2]
  guard (last.spec.length = 1 ∧ last.deps.take libs.length = libs)
  match last.deps.drop libs.length with
  | [i] => return (i,i)
  | [i,j] => guard (i ≠ j); return (i,j)
  | _ => none

def equality (a b : Family) :=
  N ⇒' holdsT (glob 202 ⋆ ♯0) ⇒'
    (glob 218 ⋆ a.code (Scalar.Bounded.args ♯1) ⋆ b.code (Scalar.Bounded.args ♯1))

def validate (first second : List Nat) (budget : Nat) (g : Graph) (m : Module) :=
  (Side.recover first c.left.name budget).any fun a =>
    (Side.recover second c.right.name budget).any fun b =>
      (roles g (a.recursive || b.recursive)).any fun (i,j) =>
        libraries g (a.recursive || b.recursive) && extensions m 204 (a.recursive || b.recursive) &&
        a.rootsAt c.left g m i && b.rootsAt c.right g m j &&
        decide (rootAt m (m.length-1) = some (equality a.frozen b.frozen))

structure Adequate (c : Comparison) (p q : V31.Module) (l r : Layout)
    (dom : Nat → Bool) (value : Nat → Nat) : Prop where
  first : c.left.Adequate dom value p l
  second : c.right.Adequate dom value q r
  substitute : ∀ n, dom n = true → ∃ v, Scalar.Bounded.Returns p l n v ∧
    Scalar.Bounded.Returns q r n v ∧ v = value n

private theorem specialize {a b : Family} (h : Checked m D) (L : Library D)
    (proof : Has D f (equality a b)) (dom : Truth D (glob 202 ⋆ numeral n) true) :
    ∃ t, Has D t (glob 218 ⋆ a.code (Scalar.Bounded.args (numeral n)) ⋆
      b.code (Scalar.Bounded.args (numeral n))) := by
  rw [← sub_var (equality a b)] at proof
  have root := h.ap (h.ap proof (numeral_typed D n)) (L.holds_intro dom)
  have arg : (fun i => sub (push (con .refl ⋆ B ⋆ (glob 202 ⋆ numeral n)) (push (numeral n) var))
      (Scalar.Bounded.args ♯1 i)) = Scalar.Bounded.args (numeral n) := by
    funext j; cases j <;> rfl
  simp only [sub,a.substitute,b.substitute,push,arg] at root
  exact ⟨_,root⟩

theorem sound (h : Checked m D) (spec : c.left.ReadsAt D dom value)
    (lib : Signed D) (loops : Loop.Pins D 204) {a b : Side}
    (pins : (a.recursive || b.recursive) = true → Pins D 221)
    (one : Side.Linked p c.left.name budget a) (two : Side.Linked q c.right.name budget b)
    (first : a.rootsAt c.left g m i = true)
    (second : b.rootsAt c.right g m j = true)
    (root : rootAt m (m.length-1) = some (equality a.frozen b.frozen)) :
    c.Adequate p q a.signature b.signature dom value := by
  have l : a.recursive = true → Pins D 221 := fun yes => pins (by rw [yes]; rfl)
  have r : b.recursive = true → Pins D 221 := fun yes => pins (by simp only [yes,Bool.or_true])
  obtain ⟨d,left⟩ := Side.sound h spec lib loops l one first
  obtain ⟨_,right⟩ := Side.sound h (c := c.right) spec lib loops r two second
  refine ⟨left,right,?_⟩
  intro n valid
  have domain : Truth D (glob 202 ⋆ numeral n) (dom n) := (d.conv.fn _).trans (spec n).1
  rw [valid] at domain
  obtain ⟨_,eq⟩ := specialize h lib.base (h.root root) domain
  have support : Support D .signed :=
    ⟨lib.mul,compact_denotes lib.base lib.bit0 lib.bit1,fun _ => lib.bound⟩
  have args := Scalar.Bounded.denotes (D := D) (n := n) (.refl _)
  have u := Side.quote_sound one loops l Family.representation
  have v := Side.quote_sound two loops r Family.representation
  obtain ⟨_,_,yes,also,same⟩ := Loops.equalRuns h lib.base loops eq
    (u.denotes lib.base support args) (v.denotes lib.base support args)
  have x := u.finish left.signature yes
  have y := v.finish right.signature also
  rw [← same] at y
  have agree := (left.point n valid).2.deterministic x.2
  exact ⟨_,x,y,Datum.word.inj (Exit.returned.inj agree)⟩

theorem adequate (h : Checked m D) (spec : c.left.Interprets dom value)
    (ok : c.validate first second budget g m = true) :
    ∃ p q l r, V31.decodeModule first = some p ∧ V31.decodeModule second = some q ∧
      Side.Linked p c.left.name budget l ∧ Side.Linked q c.right.name budget r ∧
      c.Adequate p q l.signature r.signature dom value := by
  obtain ⟨p,l,da,la,ok⟩ := Side.linked ok
  obtain ⟨q,r,db,lb,ok⟩ := Side.linked ok
  cases pos : roles g (l.recursive || r.recursive) with
  | none => rw [pos] at ok; contradiction
  | some ij =>
    obtain ⟨i,j⟩ := ij
    simp only [pos,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨_,ext⟩,left⟩,right⟩,root⟩ := ok
    obtain ⟨lib,loops,pins⟩ := pair_extensions h ext
    exact ⟨p,q,l,r,da,db,la,lb,c.sound h (spec lib) lib loops pins la lb left right root⟩

end Comparison
end Oath.BIR.Generic.Recursion
