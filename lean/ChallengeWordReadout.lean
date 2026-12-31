import OathKernel.WordReadout

open OathKernel
namespace Paper

theorem ripple_value : ∀ x : Tree,
    width (ripple x).right = width x ∧
    unsigned (ripple x).right = 2 * unsigned x % 2^width x ∧
    bit (ripple x).left = 2 * unsigned x / 2^width x :=
  @OathKernel.ripple_value

theorem signed_double : ∀ x : Tree,
    let M : Int := (2^width x : Nat)
    signed (ripple x).right % M = (2 * signed x) % M :=
  @OathKernel.signed_double

theorem double_safe : ∀ a t : Tree, flag a = flag t.left →
    let x := Tree.fork a t
    signed (shift x).right = 2 * signed x :=
  @OathKernel.double_safe

theorem check_elimination : ∀ x : Tree,
    guardedIndex x = .fork .nil (lowPair x) ∧ lowNumber (lowPair x) < 4 :=
  @OathKernel.check_elimination

theorem sum_of_odds : ∀ n : Nat, oddTotal n = n*n :=
  @OathKernel.sum_of_odds

end Paper
