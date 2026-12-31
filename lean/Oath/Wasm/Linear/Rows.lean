import Oath.Wasm.Linear.Fields
import Oath.Wasm.Linear.Scalar

namespace Oath.Wasm.Structural.Linear
open Oath.BIR.Generic (World Instruction execute projectField)
set_option backward.match.sparseCases false

variable {g : Image} {l : Layout} {c : Site} {ls : Locals} {r : Ram} {cmd : Cmd}
  {s : BIR.Generic.State} {w : World} {row : Instruction}

theorem memory_effect (h : Row g l c r ls s w row)
    (low : memoryCmd (g.plan l) l row.action = some cmd) : Effect g l c r ls s w row cmd := by
  have original := low
  cases act : row.action <;> rw [act] at low <;> try contradiction
  case guard check mode =>
    cases check <;> try contradiction
    case load =>
      obtain ⟨test,rest⟩ := guarded low
      obtain ⟨a,ok,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq; exact load_effect h act test ok
    case store slot ix src sh =>
      delta memoryCmd at low
      dsimp only at low
      cases ty : (g.plan l).kind l (.slot slot) <;> erw [ty] at low <;> try contradiction
      obtain ⟨same,eq⟩ := guarded low
      subst sh; cases eq
      exact store_effect h act ty
  case copy => exact copy_effect h act original
  case make dst form xs =>
    delta memoryCmd at low
    dsimp only at low
    cases ty : (g.plan l).kind l (.reg dst) <;> erw [ty] at low <;> try contradiction
    obtain ⟨test,eq⟩ := guarded low
    cases eq
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at test
    exact make_effect h act ty test.1.1.1 test.1.1.2 test.1.2 test.2
  case array dst width args =>
    cases width <;> try contradiction
    obtain ⟨k,test,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq; exact array_effect h act test
  case fill =>
    obtain ⟨k,test,rest⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_,eq⟩ := guarded rest
    cases eq; exact fill_effect h act test
  case length dst slot sh =>
    cases sh <;> try contradiction
    obtain ⟨test,rest⟩ := guarded low
    obtain ⟨a,ok,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; exact length_effect h act test ok
  case enumTag => exact tag_effect h act low
  case variantRead dst id src tag i bytes =>
    apply extract_effect (f := .variant id tag) h low
    · intro a hit; simp only [execute,act,hit]
    · intro miss; exact h.ok.closed bytes (by simp only [execute,act,miss])
  case extract dst src path =>
    cases path with
    | nil => contradiction
    | cons hd tail =>
      obtain ⟨f,i⟩ := hd
      cases tail <;> try contradiction
      apply extract_effect (f := f) h low
      · intro a hit; simp only [execute,act,hit]
      · intro miss; exact h.ok.supported (by simp only [execute,act,miss])
  case update slot src path take =>
    cases path with
    | nil => contradiction
    | cons hd tail =>
      obtain ⟨f,i⟩ := hd
      cases tail <;> try contradiction
      obtain ⟨test,eq⟩ := guarded low
      cases eq
      obtain ⟨scalar,fields⟩ := Bool.and_eq_true_iff.mp test
      exact update_effect h act scalar fields

theorem row_effect (h : Row g l c r ls s w row)
    (low : translate g l row.action = some cmd) : Effect g l c r ls s w row cmd := by
  dsimp only [translate] at low
  split at low
  · next valid =>
    obtain ⟨stmt,ok,code⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_,eval,run⟩ := word_effect h (Bool.and_eq_true_iff.mp valid).1 ok
    exact h.scalar (h.statement code eval) run
  · exact memory_effect h low

end Oath.Wasm.Structural.Linear
