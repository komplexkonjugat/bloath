import Oath.BIR.Generic.CallSimulation

/- Acyclic calls produce ordinary scalar roots. Follow actual helper
   bodies with their own registers and saved callers. Projection to a
   scalar path succeeds only when all continuations have been closed. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

namespace Recursion
def close : Path → Option Scalar.Path
  | .guard k c t => do return .guard k c (← close t)
  | .branch k c t f => do return .branch k c (← close t) (← close f)
  | .returned k v => some (.returned k (Output.first v))
  | .trap k i o top => some (.trap k i o top)
  | .enter .. | .resume .. => none

theorem close_sound (ok : close t = some u) :
    (observe mode false x more t).observe = Scalar.observe mode x u := by
  induction t generalizing u with
  | enter | resume => contradiction
  | returned => cases ok; rfl
  | trap => cases ok; simp only [observe,Scalar.observe]; split <;> rfl
  | guard _ _ _ ih =>
    obtain ⟨_,body,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [observe,Scalar.observe]; split
    · exact ih body
    · rfl
  | branch _ _ _ _ ih jh =>
    obtain ⟨_,yes,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,no,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [observe,Scalar.observe]; split
    · exact ih yes
    · exact jh no
end Recursion

namespace Scalar
def reconstruct (m : V31.Module) (l : Layout) (fuel : Nat) : Option Path := do
  if m.frames.length ≤ 1 then
    return (← walk m.image.code l (pathDepth fuel) fuel (initial l)).1
  else
    guard (!Recursion.isPair l.result)
    let ls ← Recursion.tables m
    let (t,_) ← Recursion.walk m.image.code ls none false l.result (pathDepth fuel) fuel (Recursion.initial l)
    Recursion.close t

theorem reconstruct_sound (ok : reconstruct m l fuel = some t)
    (h : InBounds (l.params.map Prod.snd) x) (answer : Answers (observe mode x t) e) :
    Execution m.image.code (start l x mode) e := by
  unfold reconstruct at ok
  split at ok
  · obtain ⟨⟨_,_⟩,run,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact walk_sound (w := {memory := .empty,mode}) run (initial_valid h) answer
  · obtain ⟨_,scalar,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,run,close⟩ := Option.bind_eq_some_iff.mp ok
    have result : Recursion.isPair l.result = false := by
      simp [guard] at scalar
      exact scalar
    rw [← Recursion.close_sound (more := fun _ => .fault) close] at answer
    exact Recursion.entry_sound run result h (fun _ bad => nomatch bad) answer
end Scalar
end Oath.BIR.Generic
