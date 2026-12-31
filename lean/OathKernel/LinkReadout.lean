import OathKernel.Pinned
import OathKernel.CheckedEndpoints
import OathKernel.LinkReplay

/- The generated pins use two implications for each biconditional and
   one new predicate for the two components of a lower query. Check the
   individual end points, independently of whether the sequent is true. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def encodedLaws (p r : Predicate) (l : Tree → Predicate) :=
  ¬r .nil ∧
  (∀ x, ¬query r .nil x) ∧
  (∀ op x, ways (query r (.fork op .nil) x) (leafCase p op x)) ∧
  (∀ a b op x, ways (query r (.fork op (.fork a b)) x)
    (combine op a (query r a) (query r b) (l a) zeroPred x))

def packedLaws : Nat → Predicate → Predicate → Prop
  | 0, p, r => encodedLaws p r (fun _ => zeroPred)
  | k+1, p, r => encodedLaws p r (fun a x => ∃ v : Predicate,
      (∀ y, ways (rest (first v) y) (p y)) ∧
      packedLaws k (first v) (rest v) ∧ query (rest v) a x)

theorem decode_laws (p r : Predicate) (l : Tree → Predicate) :
    encodedLaws p r l ↔ Laws p zeroPred r l := by
  have zero (a : Tree) : query zeroPred a = zeroPred := rfl
  simp only [encodedLaws, Laws, ways, zero, ← iff_iff_implies_and_implies]

theorem packed_correct (k : Nat) (p r : Predicate) :
    packedLaws k p r ↔ Equations false k p zeroPred r := by
  induction k generalizing p r with
  | zero => exact decode_laws ..
  | succ k ih =>
    rw [packedLaws,decode_laws,Equations]
    suffices (fun a x => ∃ v : Predicate, (∀ y, ways (rest (first v) y) (p y)) ∧
        packedLaws k (first v) (rest v) ∧ query (rest v) a x) = lowerTest false k p zeroPred by
      rw [this]; exact .rfl
    funext a x
    apply propext
    constructor
    · rintro ⟨v,e,t,u⟩
      exact ⟨_,_,fun y => ⟨(e y).1,(e y).2⟩,(ih ..).mp t,u⟩
    · rintro ⟨q,t,e,d,g⟩
      exact ⟨packPred q t,fun y => ⟨(e y).mp,(e y).mpr⟩,(ih ..).mpr d,g⟩

def givenTable (k : Nat) (ω : Relations) (ρ : Env) :=
  packedLaws k (ω 0) (ρ.2 0) ∧ query (ρ.2 0) (ρ.1 0) (ρ.1 0)
def testTable (k : Nat) (ω : Relations) (ρ : Env) :=
  packedLaws k (ω 0) (ρ.2 1) → query (ρ.2 1) (ρ.1 0) (ρ.1 0)
def hideTable (k : Nat) (ω : Relations) (ρ : Env) :=
  ∃ r : Predicate, packedLaws k (ω 0) r ∧ query r (ρ.1 0) (ρ.1 0)

def SplitProof (k : Nat) (a b c d e f : List Row) :=
  Proves a b (givenTable k) (testTable k) ∧
  Proves c d (givenTable k) (hideTable k) ∧
  Proves e f (hideTable k) (testTable k)

theorem split_zero : SplitProof 0 direct0Pin direct0Proof into0Pin into0Proof
    fromTable0Pin fromTable0Proof :=
  ⟨⟨fun _ _ => ⟨rfl,rfl⟩,direct0_decoded,direct0_accepted⟩,
   ⟨fun _ _ => ⟨rfl,rfl⟩,into0_decoded,into0_accepted⟩,
   ⟨fun _ _ => ⟨rfl,rfl⟩,fromTable0_decoded,fromTable0_accepted⟩⟩

theorem split_one : SplitProof 1 direct1Pin direct1Proof into1Pin into1Proof
    fromTable1Pin fromTable1Proof :=
  ⟨⟨fun _ _ => ⟨rfl,rfl⟩,direct1_decoded,direct1_accepted⟩,
   ⟨fun _ _ => ⟨rfl,rfl⟩,into1_decoded,into1_accepted⟩,
   ⟨fun _ _ => ⟨rfl,rfl⟩,fromTable1_decoded,fromTable1_accepted⟩⟩

def Mediates (k : Nat) (ω : Relations) (i : Predicate) :=
  (∀ ρ, givenTable k ω ρ → i (ρ.1 0)) ∧ (∀ ρ, i (ρ.1 0) → testTable k ω ρ)

theorem mediation_exact (k : Nat) (ω : Relations) (i : Predicate) :
    Mediates k ω i ↔ i = publicQuery false k (ω 0) := by
  rw [← forced_summary]
  constructor
  · intro h
    exact ⟨fun r x ⟨d,y⟩ => h.1 (fun _ => x,fun _ => r) ⟨(packed_correct ..).mpr d,y⟩,
      fun t x a d => h.2 (fun _ => x,fun _ => t) a ((packed_correct ..).mpr d)⟩
  intro h
  exact ⟨fun ρ ⟨d,y⟩ => h.1 _ _ ⟨(packed_correct ..).mp d,y⟩,
    fun ρ a d => h.2 _ _ a ((packed_correct ..).mp d)⟩

theorem hidden_exact (k : Nat) (ω : Relations) (ρ : Env) :
    hideTable k ω ρ ↔ publicQuery false k (ω 0) (ρ.1 0) := by
  simp only [hideTable, packed_correct, projected_query, publicQuery]

theorem no_replacement {k i : Nat} {s : Request} {pin : Bytes} {ps : List Row}
    (frame : decode pin = some ps) (ok : load ps = some s)
    (f : formula s.nodes i = true) (rank : depth s.nodes i ≤ k) (ω : Relations) :
    ¬Mediates k ω (denotes (semantics ps) i (ω 0)) := by
  intro e
  exact no_pinned_link frame ok f rank (ω 0)
    ((forced_summary ..).mpr ((mediation_exact ..).mp e))

end OathKernel
