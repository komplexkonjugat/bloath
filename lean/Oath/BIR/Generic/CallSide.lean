import Oath.BIR.Generic.Helpers
import Oath.BIR.Generic.LoopWalk

/- A comparison may pair a recursive implementation with a straight-line
   or iterative one. Decode each side once and keep its own entry, layout
   and reconstructed path. -/
namespace Oath.BIR.Generic.Recursion
open Scalar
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

def recursive : Side → Bool
  | .calls .. => true
  | .scalar .. | .loop .. => false

/- A failed observation is independent of the reconstruction budget.
   The choice of signature depends only on the linked image and name.
   Share that choice between a point observation and a proposed proof. -/
def signatureAt (p : V31.Module) (name : List Nat) : Option Layout :=
  if p.frames.any (fun f => selfEdge f.fn) then (layout p name).map (·.signature)
  else if let some plan := Loops.layout p name then some plan.signature
  else Scalar.layout p name

theorem selected_signature (sel : select p name budget = some a) :
    signatureAt p name = some a.signature := by
  unfold select at sel
  unfold signatureAt
  split at sel
  · rename_i h
    obtain ⟨_,sig,sel⟩ := Option.bind_eq_some_iff.mp sel
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp sel
    cases eq
    simp only [h,ite_true,sig,Option.map_some,signature]
  · rename_i h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases sig : Loops.layout p name with
    | some plan =>
      rw [sig] at sel
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp sel
      cases eq
      rfl
    | none =>
      rw [sig] at sel
      obtain ⟨_,hit,sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp sel
      cases eq
      exact hit

end Side
end Oath.BIR.Generic.Recursion
