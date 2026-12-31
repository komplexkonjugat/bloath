import OathKernel.CountReadout

open OathKernel
namespace Paper

theorem client_reuse : ∀ {g : Tree → Tree} {ps qs : List Row},
    Proves ps qs (presents g) countInterface → ∀ x : Tree, g x = measureList (sift x) :=
  @OathKernel.client_reuse

theorem count_rewrite : ∀ xs : List Tree,
    width (peelOne (asTree xs)) = (xs.filter present).length ∧
    direct (asTree xs) = peelOne (asTree xs) :=
  @OathKernel.count_rewrite

end Paper
