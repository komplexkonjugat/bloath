import OathKernel.IndexCost

open OathKernel
namespace Paper

theorem unroll : ∀ {t a : Nat} {h : Option NatCall} {x : NatCall}, Weak x h t a →
    ∀ ks : List RecArgs, Micro (enterCall x.raw ks) (returnCall h ks) t a :=
  @OathKernel.Weak.unroll

theorem raw_power : ∀ n t a : Nat, ReducesIndex (powerIndex n).raw t a ↔
    t+18 = 2^n*(62+n*7) ∧ a+11 = 2^n*(19+n*4) :=
  @OathKernel.raw_power

theorem explicit_cost : ∀ (x : NatCall) (t a : Nat),
    SortCost (indexClaim x false) t a ↔ t = 25 ∧ a = 0 :=
  @OathKernel.explicit_cost

theorem power_formation : ∀ n t a : Nat, SortCost (powerClaim n true) t a ↔
    t = 38 + 2*(2^n*(62+n*7)) ∧ a+9 = 2^n*(19+n*4) :=
  @OathKernel.power_formation

theorem pin_cliff : ∀ n : Nat,
    ((∃ prior, SortFits (powerClaim n true) prior 65536) ↔ n ≤ 10) ∧
    (∀ prior, SortFits (powerClaim n false) prior 65536 ↔ prior ≤ 65536) :=
  @OathKernel.pin_cliff

end Paper
