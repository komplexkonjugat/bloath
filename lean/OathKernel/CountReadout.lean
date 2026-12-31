import OathKernel.MarkedHistory
import OathKernel.CountReplay
import OathKernel.CheckedEndpoints

namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def sift (x : Tree) := Tree.fold .nil (fun p =>
  let a := p.left.left
  let t := p.right.right
  a.select t (.fork a t)) x

def measureList (x : Tree) :=
  Tree.fold .nil (fun p => .fork .nil p.right.right) x

def direct (x : Tree) := Tree.fold .nil (fun p =>
  let t := p.right.right
  p.left.left.select t (.fork .nil t)) x

def asTree : List Tree → Tree
  | [] => .nil
  | a :: xs => .fork a (asTree xs)

def present : Tree → Bool
  | .nil => false
  | .fork .. => true

theorem sift_filter (xs : List Tree) : sift (asTree xs) = asTree (xs.filter present) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | nil =>
      rw [List.filter_cons, ite_eq_right (by decide)]
      exact ih
    | fork l r =>
      rw [List.filter_cons, ite_eq_left (show present (.fork l r) = true from rfl)]
      exact congrArg (Tree.fork (.fork l r)) ih

theorem measure_length (xs : List Tree) : width (measureList (asTree xs)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact congrArg Nat.succ ih

/- The client checks only the common contract. The two provider pins
   contain different programs. At use, instantiate the free service
   symbol by the graph of the pinned program itself. -/

def graphOf (g : Tree → Tree) (p : Tree) := p.right = g p.left
def filteredSize (x : Tree) := measureList (sift x)
def peelOne (x : Tree) :=
  let t := direct x.right
  x.select .nil (x.left.select t (.fork .nil t))

def presents (g : Tree → Tree) (ω : Relations) (_ : Env) :=
  ∀ p, ways (ω 0 p) (graphOf g p)

def countInterface (ω : Relations) (_ : Env) :=
  ∃ R : Predicate, ∀ p, ways (ω 0 p) (R p) ∧ ways (R p) (graphOf filteredSize p)

theorem count_client : Proves graphClientPin graphClientProof countInterface (presents filteredSize) :=
  ⟨fun _ _ => ⟨rfl,rfl⟩,graphClient_decoded,graphClient_accepted⟩

theorem count_providers :
    Proves graphFusedPin graphFusedProof (presents direct) countInterface ∧
    Proves graphPeeledPin graphPeeledProof (presents peelOne) countInterface :=
  ⟨⟨fun _ _ => ⟨rfl,rfl⟩,graphFused_decoded,graphFused_accepted⟩,
   ⟨fun _ _ => ⟨rfl,rfl⟩,graphPeeled_decoded,graphPeeled_accepted⟩⟩

theorem client_reuse {g : Tree → Tree} {ps qs : List Row}
    (provider : Proves ps qs (presents g) countInterface) (x : Tree) :
    g x = measureList (sift x) := by
  let ω : Relations := fun _ => graphOf g
  let ρ := plain (fun _ => .nil)
  have localContract := provider.valid ω ρ (fun _ => ⟨id,id⟩)
  have law := count_client.valid ω ρ localContract
  exact (law (.fork x (g x))).1 rfl

theorem count_rewrite (xs : List Tree) :
    width (peelOne (asTree xs)) = (xs.filter present).length ∧
    direct (asTree xs) = peelOne (asTree xs) := by
  rw [client_reuse count_providers.1,client_reuse count_providers.2,sift_filter,measure_length]
  exact ⟨rfl,rfl⟩

end OathKernel
