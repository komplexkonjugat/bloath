import Oath.Consistency
import Oath.Module
import Oath.BIR.ImmutableRoots
import Oath.BIR.Generic.ImmutableRefusal
import Oath.BIR.Release
import Oath.BIR.Generic.Enum
import Oath.BIR.Generic.Legacy
import Oath.BIR.Generic.LegacyMemory
import Oath.BIR.Generic.LegacyPair
import Oath.BIR.Generic.Strings
import Oath.BIR.Generic.Constants
import Oath.BIR.Generic.Loans
import Oath.BIR.Generic.Depth
import Oath.BIR.Generic.Summaries
import Oath.BIR.Generic.LegacyCalls
import Oath.BIR.Generic.FloatSteps
import Oath.BIR.Generic.Simd
import Oath.BIR.Generic.SafetyRefusal
import Oath.BIR.Generic.SafetyAuthorization
import Oath.BIR.Generic.Project
import Oath.BIR.Claims
import Oath.BIR.Observations
import Oath.BIR.CheckedEdits
import Oath.BIR.Pin
import Oath.BIR.Counter
import Oath.Ground
import Oath.Wasm
import Oath.X64
import Oath.Wasm.Replay.Validate
import Oath.X64.Replay.Validate
import Oath.Source

namespace Oath
open BIR.Wire (itemAt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
/-- The actual closed signature types are themselves well formed. Use the
    same declaration check as the surface semantics, with ordinary kernel
    reduction for each of the 25 cases. -/
theorem signature_formed (c : Prim) : Checks [] (.con c) (signature c) := by
  have ok : ((declare [] .start (signature c) (.con c)).run 250000).isSome = true := by
    cases c <;> decide +kernel
  obtain ⟨⟨h,_⟩,_⟩ := Option.isSome_iff_exists.mp ok
  exact h.down

theorem Valid.take (v : Valid E) (n : Nat) : Valid (E.take n) := by
  induction v with
  | start => simp; exact .start
  | @extend E b h c ih =>
    by_cases le : n ≤ E.length
    · rw [Index.take_left le]
      exact ih
    · rw [List.take_of_length_le (by rw [List.length_append,List.length_singleton]; exact Nat.lt_of_not_ge le)]
      exact .extend h c

/-- Neither kind of checked slot can supply a contradiction, including
    through a type that computes to the contradictory identity. -/
theorem Derives.no_contradiction (h : Derives [] m proofs E) {i : Nat} {b : Binding}
    (get : itemAt E i = some b) :
    ¬ Conv (defs E) b.ty contradictionType := by
  intro eq
  have v := h.valid .start
  exact module_consistency v ⟨Term.glob i, (Ty.glob get (v.closed get).1).conv eq⟩

/-- Conversion has no access to the witness used by the consistency model. -/
theorem Red.opaqueSlot {E : Env} {i : Nat} {b : Binding}
    (h : Red (defs E) (.glob i) t) (slot : itemAt E i = some b) (hidden : b.transparent = false) :
    t = .glob i := by
  induction h with
  | refl => rfl
  | step _ s ih =>
    subst_vars
    cases s with
    | glob => rfl
    | delta p _ => simp [defs,slot,hidden] at p

theorem opaque_ne_rigid {E : Env} {i : Nat} {b : Binding}
    (slot : itemAt E i = some b) (hidden : b.transparent = false) (head : tag t = some k) :
    ¬ Conv (defs E) (.glob i) t := by
  rintro ⟨u,left,right⟩
  have h := right.tag head
  rw [left.opaqueSlot slot hidden] at h
  contradiction

end Oath
