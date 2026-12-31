import OathKernel.Ordinal
import OathKernel.Interfaces

/- A finite acyclic network of parameterized assertions. Registers may
   be read any number of times, including from both inputs of one gate.
   Gate choices are shared at every use of a result. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def larger (u v : List Nat) :=
  if earlier (rankWord u) (rankWord v) then v else u

def depthWord : Nat → List Nat
  | 0 => []
  | i+1 => [i]

def together (F G : Operator) : Operator := fun p => packPred (F p) (G p)

structure Gate where
  left : Nat
  right : Nat
  dest : Nat
  depth : Nat

abbrev Store := Nat → Operator
abbrev Ranks := Nat → List Nat

def Gate.word (g : Gate) (r : Ranks) :=
  depthWord g.depth ++ larger (r g.left) (r g.right)

def Gate.fire (g : Gate) (s : Store) (f : Operator) :=
  f ∘ together (s g.left) (s g.right)

/- The last instruction is at the head of the list. An overwritten
   register still contributes to every gate that already used it. -/
def ranks : List Gate → Ranks
  | [] => fun _ => []
  | g::gs => updateVar (ranks gs) g.dest (g.word (ranks gs))

inductive Network : List Gate → Store → Prop where
  | input : Network [] (fun _ => id)
  | write {gs : List Gate} {s : Store} {f : Operator} (g : Gate) :
      Network gs s → Describes g.depth f →
      Network (g::gs) (updateVar s g.dest (g.fire s f))

def Output (gs : List Gate) (j : Nat) (F : Operator) :=
  ∃ s f, Network gs s ∧ Describes 0 f ∧ F = f ∘ s j

def completeStore (r : Ranks) : Store := fun i => tower (r i)

variable {u v : List Nat} {s : Store} {gs : List Gate} {g : Gate} {f : Operator}

theorem larger_spec (u v : List Nat) : Incl u (larger u v) ∧ Incl v (larger u v) := by
  unfold larger
  split
  next lt => exact ⟨(strict_word lt).1,Incl.identity _⟩
  next no =>
    refine ⟨Incl.identity _,?_⟩
    rcases level_cases u v with h | h
    · rcases (inclusion_order ..).mp h with e|lt
      · exact ((same_level ..).mpr e).2
      exact False.elim (no lt)
    exact h

theorem depth_word (n : Nat) (F : Operator) : Level (depthWord n) F ↔ Describes n F := by
  cases n
  · exact Level.zero
  exact single_level ..

theorem Network.upper (a : Network gs s) : ∀ i, Level (ranks gs i) (s i) := by
  induction a with
  | input => exact fun _ => Level.id []
  | @write gs s f g _ valid ih =>
    intro i
    rw [ranks,updateVar,updateVar]
    split
    · have h := larger_spec (ranks gs g.left) (ranks gs g.right)
      exact ((depth_word ..).mpr valid).compose
        ((h.1 _ (ih _)).pack (h.2 _ (ih _)))
    exact ih _

theorem pick_larger (u v : List Nat) :
    ∃ h, Describes 0 h ∧ h ∘ together (tower u) (tower v) = tower (larger u v) := by
  unfold larger
  split
  · exact ⟨rest,Describes.read.pull ((Routed.constant (key 1)).pair .input),rfl⟩
  exact ⟨first,Describes.read.pull (Routed.nil.pair .input),rfl⟩

theorem gate_complete (g : Gate) (r : Ranks) :
    ∃ f, Describes g.depth f ∧ g.fire (completeStore r) f = tower (g.word r) := by
  obtain ⟨h,p,e⟩ := pick_larger (r g.left) (r g.right)
  have d := (depth_word g.depth _).mp (Level.tower _)
  refine ⟨_,d.pre p,?_⟩
  rw [Gate.word,tower_append]
  exact congrArg (fun z : Operator => tower (depthWord g.depth) ∘ z) e

theorem network_simultaneous (gs : List Gate) : Network gs (completeStore (ranks gs)) := by
  induction gs with
  | nil => exact .input
  | cons g gs ih =>
    obtain ⟨f,p,e⟩ := gate_complete g (ranks gs)
    have a := Network.write g ih p
    rw [e] at a
    have same : completeStore (ranks (g::gs)) = updateVar (completeStore (ranks gs))
        g.dest (tower (g.word (ranks gs))) := by
      funext i
      rw [completeStore,ranks,updateVar,updateVar]
      split <;> rfl
    rw [same]
    exact a

theorem network_exact (gs : List Gate) (j : Nat) (F : Operator) :
    Output gs j F ↔ Level (ranks gs j) F := by
  constructor
  · rintro ⟨_,_,a,p,rfl⟩
    exact (a.upper j).after p
  intro h
  obtain ⟨_,a,e⟩ := (Level.factor ..).mp h
  exact ⟨_,_,network_simultaneous gs,a,e⟩

theorem network_separation (gs : List Gate) :
    ∃ s, Network gs s ∧ ∀ j u, lowerWord u (ranks gs j) →
      ∀ F, Level u F → ∀ p, F p ≠ s j p :=
  ⟨_,network_simultaneous gs,fun _ _ lt _ h => principal_separation lt h⟩

theorem network_order (gs hs : List Gate) (i j : Nat) :
    (∀ F, Output gs i F → Output hs j F) ↔
      rankWord (ranks gs i) = rankWord (ranks hs j) ∨ lowerWord (ranks gs i) (ranks hs j) := by
  simp only [network_exact]
  exact inclusion_order ..

/- The syntactic converse fixes two data and two predicate names per
   gate, even though arbitrarily many results can be shared. -/
inductive RowNetwork : List Gate → Store → Prop where
  | input : RowNetwork [] (fun _ => id)
  | write {gs : List Gate} {s : Store} {f : Operator} (g : Gate) :
      RowNetwork gs s → Native false 2 g.depth f →
      RowNetwork (g::gs) (updateVar s g.dest (g.fire s f))

theorem row_network (gs : List Gate) (s : Store) : RowNetwork gs s ↔ Network gs s := by
  constructor
  · intro h
    induction h with
    | input => exact .input
    | write g _ a ih => exact .write g ih (native_depth a)
  intro h
  induction h with
  | input => exact .input
  | write g _ a ih => exact .write g ih (two_registers a)

end OathKernel
