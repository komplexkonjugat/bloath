import Refusal

/- Close the eight universal word refusals on the literal v33 fixtures.
   The compiled suite separately checks the faulty graphs and bindings. -/
open Oath.BIR Checks.WordCases Refusal
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

namespace WordReplay

private theorem close {c : Case} (refusal : WordRefusal c wire)
    (dec : Generic.V31.decodeModule bytes = Generic.V31.decodeModule wire) :
    Disagrees c.claim bytes c.x c.actual :=
  refusal.2.2.1 bytes dec

theorem width_linked : Disagrees width.claim (fixture% "words/clip") 1 (.normal 256) :=
  close width_refused rfl

theorem mask_linked : Disagrees mask.claim (fixture% "words/left") 16 (.normal 1) :=
  close mask_refused rfl

theorem arithmetic_linked :
    Disagrees Checks.WordCases.arithmetic.claim (fixture% "words/right") 1 (.normal 0) :=
  close arithmetic_refused rfl

theorem checked_linked :
    Disagrees checked.claim (fixture% "words/count") 8 (.trap .shiftOutOfBounds (some 1)) :=
  close checked_refused rfl

theorem inferred_linked :
    Disagrees inferred.claim (fixture% "words/inferred") 9 (.proofGap (some 1)) :=
  close inferred_refused rfl

theorem andOr_linked : Disagrees andOr.claim (fixture% "words/parity") 0 (.normal 1) :=
  close andOr_refused rfl

theorem neighbor_linked : Disagrees neighbor.claim (fixture% "words/paint") 0 (.normal 3) :=
  close neighbor_refused rfl

theorem proved_linked : Disagrees proved.claim (fixture% "words/proved") 2 (.proofGap (some 4)) :=
  close proved_refused rfl

end WordReplay

#print axioms WordReplay.width_linked
#print axioms WordReplay.mask_linked
#print axioms WordReplay.arithmetic_linked
#print axioms WordReplay.checked_linked
#print axioms WordReplay.inferred_linked
#print axioms WordReplay.andOr_linked
#print axioms WordReplay.neighbor_linked
#print axioms WordReplay.proved_linked

open Lean in
run_cmd
  for thm in [``WordReplay.width_linked, ``WordReplay.mask_linked, ``WordReplay.arithmetic_linked,
              ``WordReplay.checked_linked, ``WordReplay.inferred_linked, ``WordReplay.andOr_linked,
              ``WordReplay.neighbor_linked, ``WordReplay.proved_linked] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
