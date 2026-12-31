import OathKernel.Dependent.Typing

/- Select the primitive contractions for the shared, metered spine.
   Every selection returns a proof of Oath.Root. Compile these matches
   without the sparse matcher to keep the closure constructive. -/
namespace OathKernel.Dependent
open Oath Oath.Term

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

private def strict : Term → Bool
  | con .natElim ⋆ _ ⋆ _ ⋆ _
  | con .vecElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _
  | con .idElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _
  | con .first ⋆ _ ⋆ _ | con .second ⋆ _ ⋆ _
  | con .boolElim ⋆ _ ⋆ _ ⋆ _ | con .boolElim1 ⋆ _ ⋆ _ ⋆ _
  | con .listElim ⋆ _ ⋆ _ ⋆ _ ⋆ _ | con .listElim1 ⋆ _ ⋆ _ ⋆ _ ⋆ _ => true
  | _ => false

private def contract : (f a : Term) → Option {r // Root f a r}
  | con .natElim ⋆ _ ⋆ z ⋆ _, con .zero => some ⟨z,.nz⟩
  | con .natElim ⋆ P ⋆ z ⋆ s, con .succ ⋆ n =>
    some ⟨s ⋆ n ⋆ (con .natElim ⋆ P ⋆ z ⋆ s ⋆ n),.ns⟩
  | con .vecElim ⋆ _ ⋆ _ ⋆ z ⋆ _ ⋆ _, con .nil ⋆ _ => some ⟨z,.vz⟩
  | con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ _, con .cons ⋆ _ ⋆ n ⋆ x ⋆ xs =>
    some ⟨s ⋆ n ⋆ x ⋆ xs ⋆ (con .vecElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ n ⋆ xs),.vs⟩
  | con .idElim ⋆ _ ⋆ _ ⋆ _ ⋆ d ⋆ _, con .refl ⋆ _ ⋆ _ => some ⟨d,.j⟩
  | con .first ⋆ _ ⋆ _, con .pair ⋆ _ ⋆ _ ⋆ x ⋆ _ => some ⟨x,.fst⟩
  | con .second ⋆ _ ⋆ _, con .pair ⋆ _ ⋆ _ ⋆ _ ⋆ y => some ⟨y,.snd⟩
  | con .boolElim ⋆ _ ⋆ t ⋆ _, con .yes => some ⟨t,.bt⟩
  | con .boolElim ⋆ _ ⋆ _ ⋆ f, con .no => some ⟨f,.bf⟩
  | con .boolElim1 ⋆ _ ⋆ t ⋆ _, con .yes => some ⟨t,.bt1⟩
  | con .boolElim1 ⋆ _ ⋆ _ ⋆ f, con .no => some ⟨f,.bf1⟩
  | con .listElim ⋆ _ ⋆ _ ⋆ z ⋆ _, con .empty ⋆ _ => some ⟨z,.lz⟩
  | con .listElim ⋆ A ⋆ P ⋆ z ⋆ s, con .link ⋆ _ ⋆ x ⋆ xs =>
    some ⟨s ⋆ x ⋆ xs ⋆ (con .listElim ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs),.ls⟩
  | con .listElim1 ⋆ _ ⋆ _ ⋆ z ⋆ _, con .empty ⋆ _ => some ⟨z,.lz1⟩
  | con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s, con .link ⋆ _ ⋆ x ⋆ xs =>
    some ⟨s ⋆ x ⋆ xs ⋆ (con .listElim1 ⋆ A ⋆ P ⋆ z ⋆ s ⋆ xs),.ls1⟩
  | _,_ => none

variable {E : Oath.Env}

private def lookup (v : PrefixOK E) (i : Nat) :
    ReplayCheck.Eval (ReplayCheck.Head (equations E) (glob i)) := do
  match h : nth E i with
  | none => ReplayCheck.refuse .malformed "global"
  | some b =>
    if visible : b.transparent then
      return .again b.body (.step .refl (definition_meaning v h visible))
    return .done (.ready (glob i) .refl)

def head (v : PrefixOK E) (x : Term) : Checked (Red (equations E) x) :=
  let step := ReplayCheck.spine ⟨lookup v,strict,contract⟩ maxDepth x
  fun gas => ((step >>= ReplayCheck.finish) gas).toOption

private def both (go : Compare Eq) (op : Term → Term → Term) (a b x y : Term) :
    Oath.Run (Found (op a b = op x y)) := do
  let .yes l ← go a x | return .miss
  let .yes r ← go b y | return .miss
  return .yes (by rw [l,r])

private def children (go : Compare Eq) : Compare Eq
  | .app f x,.app g y => both go Term.app f x g y
  | .lam f x,.lam g y => both go Term.lam f x g y
  | .pi f x,.pi g y => both go Term.pi f x g y
  | .var i,.var j | .glob i,.glob j | .univ i,.univ j =>
    if eq : i = j then pure (.yes (by rw [eq])) else pure .miss
  | .con i,.con j => if eq : i = j then pure (.yes (by rw [eq])) else pure .miss
  | _,_ => pure .miss

-- Structural comparison of shared syntax must be metered on both paths.
def same : Nat → Compare Eq
  | 0,_,_ => failure
  | n+1,a,b => Oath.tick *> children (same n) a b

end OathKernel.Dependent
