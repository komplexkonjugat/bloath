import Checks.Translator
import Oath.BIR.ImmutableRoots

/- Reproduce the three imports from the distributed mathematical DAG.
   The checker sees every declaration and proof after relocation. The
   native tests reproduce the remaining segments from actual sources. -/
namespace Checks
open Oath Oath.Term Oath.BIR

namespace Views
open Oath.BIR.Generic.Immutable

def claim : Spec := ⟨[.view none],.u32,394,395,396,397,
  [(394,lam lists Y),(395,lam lists (numeral 1)),(396,lam lists Y),(397,lam lists (numeral 1))]⟩

def meaning : Meaning := ⟨fun _ => true,fun _ => 1,fun _ => true,fun _ => 1⟩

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

def readRequest : Request :=
  ⟨"oath_input:probe.read".toList.map Char.toNat,none,marked [0]⟩
def callRequest : Request :=
  ⟨"oath_input:probe.call".toList.map Char.toNat,
    some ("oath_input:probe.mid".toList.map Char.toNat),marked []⟩

theorem interprets : claim.Interprets meaning := by
  letI : LawfulBEq Nat := @LawfulBEq.mk Nat _ ⟨fun {a} => Nat.beq_refl a⟩ Nat.eq_of_beq_eq_true
  constructor
  intro D _ eq xs ts
  match xs, ts with
  | [_], _ =>
    exact ⟨(one (eq (394,lam lists Y) (by decide)) _).conv,
      (one (eq (395,lam lists (numeral 1)) (by decide)) _).conv,
      (one (eq (396,lam lists Y) (by decide)) _).conv,
      (one (eq (397,lam lists (numeral 1)) (by decide)) _).conv⟩
  | _::_::_, h => simp [claim] at h

end Views
end Checks
