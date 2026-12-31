import Oath.BIR.Generic.CallAdequacy
import Oath.BIR.Generic.LoopAdequacy

/- A comparison may pair a recursive implementation with a straight-line
   or iterative one. Decode each side once and keep its own entry, layout
   and reconstructed path, including the scalar's original unfueled roots. -/
namespace Oath.BIR.Generic.Recursion
open Scalar Term
set_option backward.match.sparseCases false

inductive Side where
  | scalar (l : Layout) (t : Scalar.Path)
  | loop (plan : Loops.Plan) (t : Loops.Path)
  | calls (plan : Plan) (b : Body)

namespace Side

def signature : Side → Layout
  | .scalar l _ => l
  | .loop l _ => l.signature
  | .calls l _ => l.signature

def select (p : V31.Module) (name : List Nat) (budget : Nat) : Option Side := do
  if p.frames.any (fun f => selfEdge f.fn) then
    let plan ← layout p name
    return .calls plan (← reconstruct p plan budget)
  if let some plan := Loops.layout p name then
    return .loop plan (← Loops.reconstruct p plan budget)
  let l ← Scalar.layout p name
  return .scalar l (← Scalar.reconstruct p l budget)

def recover (wire name : List Nat) (budget : Nat) :=
  (V31.decodeModule wire).bind fun p => select p name budget

def Linked (p : V31.Module) (name : List Nat) (budget : Nat) : Side → Prop
  | .scalar l t => Scalar.layout p name = some l ∧ Scalar.reconstruct p l budget = some t
  | .loop l t => Loops.layout p name = some l ∧ Loops.reconstruct p l budget = some t
  | .calls l b => layout p name = some l ∧ reconstruct p l budget = some b

theorem selected (sel : select p name budget = some a) : Linked p name budget a := by
  unfold select at sel
  split at sel
  · obtain ⟨_,sig,sel⟩ := Option.bind_eq_some_iff.mp sel
    obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp sel
    cases eq; exact ⟨sig,run⟩
  · split at sel
    · rename_i sig
      obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp sel
      cases eq; exact ⟨sig,run⟩
    · obtain ⟨_,sig,sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp sel
      cases eq; exact ⟨sig,run⟩

theorem linked (ok : (recover wire name budget).any test = true) :
    ∃ p a, V31.decodeModule wire = some p ∧ Linked p name budget a ∧ test a = true := by
  obtain ⟨a,ok,pass⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨p,dec,sel⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,a,dec,selected sel,pass⟩

def constant (t : Scalar.Path) : Family :=
  ⟨fun ρ => lam N (shift 1 (Scalar.render .frozen .signed ρ t)),
    fun x _ => Scalar.observe .frozen x t,by
      intro σ ρ
      simp only [sub,N,sub_shift_one,Scalar.sub_render]⟩

-- Weaken the inputs before quotation. Traversing the rendered tree to
-- shift it afterwards would expand every shared arithmetic operand.
def lifted (t : Scalar.Path) : Family :=
  ⟨fun ρ => lam N (Scalar.render .frozen .signed (liftArgs ρ) t),
    fun x _ => Scalar.observe .frozen x t,by
      intro σ ρ
      unfold liftArgs
      simp only [sub,N,Scalar.sub_render,sub_shift_one]⟩

@[csimp] theorem constant_lifted : constant = lifted := by
  funext t
  have eq (ρ) : shift 1 (Scalar.render .frozen .signed ρ t) =
      Scalar.render .frozen .signed (liftArgs ρ) t := by
    unfold liftArgs
    simp only [shift,rename_as_sub,Scalar.sub_render]
  unfold constant lifted
  congr 1
  funext ρ
  rw [eq]

theorem constant_sound (ok : Scalar.reconstruct p l budget = some t) (k : Site) (d : Pred) :
    (constant (.guard k d t)).Sound D .signed p l .frozen d := by
  constructor
  · intro ρ x L support args n
    have eq := Scalar.render_denotes (mode := .frozen) L support args (.guard k d t)
    have beta : Conv D (lam N (shift 1 (Scalar.render .frozen .signed ρ (.guard k d t))) ⋆ numeral n)
        (inst (shift 1 (Scalar.render .frozen .signed ρ (.guard k d t))) (numeral n)) := .root .beta
    rw [inst_shift] at beta
    exact beta.trans eq
  · intro x n bad
    simp only [constant,Scalar.observe,bad,Bool.false_eq_true,ite_false]
  · intro x n e small answer
    exact Scalar.reconstruct_sound ok small
      (Scalar.check_pass (k := k) (g := some d) (t := t) (mode := .frozen) (x := x) answer).2

def quotePath (base : Nat) (d : Pred) : Side → Family
  | .scalar l t => constant (.guard (position l (Scalar.initial l)) d t)
  | .loop l t => Loops.quotePath .frozen base .signed
      (Loops.guarded (Loops.site l.signature (Loops.initial l.signature)) d t)
  | .calls _ b => b.quotePath .frozen (base+17) .signed d

def recursive : Side → Bool
  | .calls .. => true
  | .scalar .. | .loop .. => false

theorem quote_sound {a : Side} (link : Linked p name budget a)
    (loops : Loop.Pins D base) (pins : a.recursive = true → Pins D (base+17)) (d : Pred) :
    (a.quotePath base d).Sound D .signed p a.signature .frozen d := by
  cases a with
  | scalar l t => exact constant_sound link.2 (position l (Scalar.initial l)) d
  | loop l t => exact Loops.quote_sound link.2 loops (Loops.site l.signature (Loops.initial l.signature)) d
  | calls => exact Recursion.quote_sound link.2 (pins rfl)

def frozen (a : Side) := a.quotePath 204 Family.representation

def imports : Side → List Nat
  | .scalar .. => [1]
  | .loop .. => [1,2]
  | .calls .. => [1,2,3]

def roots (c : Scalar.Bounded) (a : Side) : Roots :=
  match a with
  | .scalar l t => c.roots (.guard (position l (Scalar.initial l)) Family.representation t)
  | _ => a.frozen.bounded c

def rootsAt (c : Scalar.Bounded) (g : Graph) (m : Module) (i : Nat) (a : Side) :=
  let j := Graph.start g i
  let r := a.roots c
  (V31.nth g i).any (fun s => s.spec.length == 2 && s.deps.take a.imports.length == a.imports) &&
    decide (c.witness < 2^63 ∧ Scalar.Bounded.shape a.signature ∧
      bodyAt m 202 = some c.domain ∧ bodyAt m 203 = some c.function ∧
      rootAt m j = some r.entry ∧ rootAt m (j+1) = some r.live)

theorem sound {c : Scalar.Bounded} {value : Nat → Nat} {a : Side}
    (h : Checked m D) (spec : c.ReadsAt D dom value)
    (lib : Signed D) (loops : Loop.Pins D 204) (pins : a.recursive = true → Pins D 221)
    (link : Linked p c.name budget a) (ok : a.rootsAt c g m i = true) :
    Red D (glob 202) c.domain ∧ c.Adequate dom value p a.signature := by
  obtain ⟨_,sig,d,fn,entry,live⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  refine ⟨h.body d,?_⟩
  have law := quote_sound link loops pins Family.representation
  cases a with
  | scalar => exact c.sound h lib spec (h.body d) (h.body fn) sig link.2 (h.root entry) (h.root live)
  | loop | calls =>
    exact Family.bounded_sound h lib loops spec (h.body d) (h.body fn) sig law (h.root entry) (h.root live)

end Side
end Oath.BIR.Generic.Recursion
