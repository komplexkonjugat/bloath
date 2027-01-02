import Checks.Translator
import Oath.BIR.Generic.ImmutableExecution

namespace Checks.Views
open Oath.BIR
open Oath.BIR.Generic.Immutable

def marked (xs : List Nat) : Inputs := [.view none xs]

-- Reverse the two operands of mid in the linked fixture. The failing
-- clause belongs to definition 1, the call to definition 0. Changing just
-- the terminator tag to 8 transfers blame back to the failing instruction.
def trapCases (bytes read : List Nat) : Bool :=
  let bad := (bytes.set 393 6).set 396 5
  let test := fun input fault steps =>
    (Generic.Immutable.decode input).any fun p => runTrap p.code fault steps (start (marked [0]))
  let req := AttributedTrap.requiresClause 0 (some 6) 1 (some 0)
  let assertion := AttributedTrap.assertionFailed 1 (some 0)
  let changed := bad.set 755 8
  test bad req 13 && test changed assertion 13 &&
    !test bad assertion 13 && !test changed req 13 &&
    !test bad (.requiresClause 1 (some 6) 1 (some 0)) 13 &&
    !test bad (.requiresClause 0 (some 0) 1 (some 6)) 13 &&
    !test bad req 1 && !test read assertion 2

end Checks.Views
