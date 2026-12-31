import OathKernel.Histories

/- A single graph gives one state per finite history. Its existence
   differs from allowing an extension at each individual challenge.
   The cost of the passage is exact already for one fixed formula. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

abbrev BinaryRelation := Tree → Predicate
def Functional (V : BinaryRelation) :=
  (∀ h, ∃ y, V h y) ∧ (∀ h y z, V h y → V h z → y = z)

def StrategyGraph (r : Game) (x : Tree) (V : BinaryRelation) :=
  Functional V ∧ V .nil x ∧ ∀ h a y z, V h y → V (.fork a h) z → r y a z

def ChooseGraphs := ∀ r x, Win r x → ∃ V, StrategyGraph r x V

def ExtractTable (c : Tree) :=
  ∀ p x, signedWin true p true c x → lowerAt 1 p c x

def ExtractSigned := ∀ p s c x, signedWin true p s c x →
  ∃ q, Extends p q ∧ Asserts s (truth 0 q c x)

variable {p V : Predicate} {Q : BinaryRelation} {c x : Tree} {r : Game}

theorem StrategyGraph.wins (h : StrategyGraph r x Q) : Win r x := by
  apply win_by (P := fun y => ∃ i, Q i y) _ ⟨_,h.2.1⟩
  rintro y ⟨i,t⟩ a
  obtain ⟨z,e⟩ := h.1.1 (.fork a i)
  exact ⟨z,h.2.2 i a _ _ t e,_,e⟩

theorem StrategyGraph.plan (h : StrategyGraph (boardAt p) x Q) :
    Plan p (fun e => Q e.left e.right) x := by
  intro i a
  obtain ⟨y,e⟩ := h.1.1 i
  obtain ⟨z,t⟩ := h.1.1 (.fork a i)
  refine ⟨y,z,h.2.2 i a y z e t,t,?_,fun b u => h.1.2 i b y u e⟩
  rintro rfl
  exact h.1.2 .nil _ _ e h.2.1

def planGraph (x : Tree) (V : Predicate) : BinaryRelation :=
  fun h y => (h = .nil ∧ y = x) ∨ (h ≠ .nil ∧ V (.fork h y))

theorem Plan.graph (e : Plan p V x) : StrategyGraph (boardAt p) x (planGraph x V) := by
  have pair (h a : Tree) : ∃ y z, (∀ s, planGraph x V h s → s = y) ∧
      planGraph x V (.fork a h) z ∧ boardAt p y a z := by
    obtain ⟨y,z,b,k,j,l⟩ := e h a
    refine ⟨y,z,?_,.inr ⟨(by intro u; cases u),k⟩,b⟩
    rintro s (⟨u,v⟩|⟨_,v⟩)
    · exact v.trans (j u).symm
    exact l _ v
  have single (h y z) (u : planGraph x V h y) (t : planGraph x V h z) : y = z := by
    obtain ⟨_,_,a,_⟩ := pair h .nil
    exact (a _ u).trans (a _ t).symm
  refine ⟨⟨?_,single⟩,.inl ⟨rfl,rfl⟩,?_⟩
  · intro h
    cases h with
    | nil => exact ⟨x,.inl ⟨rfl,rfl⟩⟩
    | fork a h =>
      obtain ⟨_,_,_,t,_⟩ := pair h a
      exact ⟨_,t⟩
  intro h a y z b q
  obtain ⟨u,v,g,j,l⟩ := pair h a
  rw [g y b,single _ _ _ q j]
  exact l

theorem Template.graph (e : Template c) (p : Predicate) (x : Tree) :
    lowerAt 1 p c x ↔ ∃ V, StrategyGraph (boardAt p) x V := by
  constructor
  · rintro ⟨q,h,j⟩
    have a := (e.1 q x).mp j
    rw [extends_eq h] at a
    exact ⟨_,a.graph⟩
  rintro ⟨V,h⟩
  exact ⟨packPred (fun e => V e.left e.right) p,fun _ => .rfl,(e.1 ..).mpr h.plan⟩

theorem Template.cost (e : Template c) : ExtractTable c ↔ ChooseGraphs := by
  constructor
  · intro h r x u
    exact (e.graph (gameTable r) x).mp (h _ _ ((e.play ..).mpr u))
  exact fun h p x u => (e.graph ..).mpr (h _ _ ((e.play ..).mp u))

def lineHistory : Nat → Tree
  | 0 => .nil
  | i+1 => .fork .nil (lineHistory i)

theorem ChooseGraphs.dependent (h : ChooseGraphs) : GraphSteps := by
  intro P r x b u
  have e : Win (advanceTime r) (timed 0 x) := by
    apply win_by (P := fun t => ∃ i y, P i y ∧ t = timed i y) _ ⟨0,x,b,rfl⟩
    rintro _ ⟨i,y,k,rfl⟩ _
    obtain ⟨z,t,f⟩ := u i y k
    exact ⟨timed (i+1) z,⟨i,rfl,rfl,t⟩,_,_,f,rfl⟩
  obtain ⟨V,v,a,m⟩ := h _ _ e
  let F := fun i y => V (lineHistory i) (timed i y)
  have next (i y) (t : F i y) : ∃ z, F (i+1) z := by
    obtain ⟨z,l⟩ := v.1 (.fork .nil (lineHistory i))
    obtain ⟨j,f,k,_⟩ := m _ _ _ _ t l
    have eq : i = j := key_injection f
    subst j
    have same : z = timed (i+1) z.right := by
      cases z
      · contradiction
      exact congrArg (fun w => Tree.fork w _) k
    exact ⟨z.right,(congrArg (V _) same).mp l⟩
  refine ⟨F,a,?_,fun i y z t l => (Tree.fork.inj (v.2 _ _ _ t l)).2,?_⟩
  · intro n
    induction n with
    | zero => exact ⟨x,a⟩
    | succ i ih => exact ih.elim (next i)
  intro i y z t l
  obtain ⟨j,f,_,k⟩ := m (lineHistory i) .nil _ _ t l
  have eq : i = j := key_injection f
  subst j
  exact k

theorem GraphSteps.extractSigned (h : GraphSteps) : ExtractSigned :=
  fun _ _ _ _ => h.extension

theorem ExtractSigned.table (h : ExtractSigned) (c : Tree) : ExtractTable c :=
  fun p x => h p true c x

theorem signed_extraction :
    (ExtractSigned ↔ GraphSteps) ∧ (ChooseGraphs ↔ GraphSteps) ∧
    ∃ c, Template c ∧ (ExtractTable c ↔ GraphSteps) := by
  obtain ⟨c,e⟩ := fixed_plan
  have up : GraphSteps → ChooseGraphs :=
    fun h => e.cost.mp (ExtractSigned.table h.extractSigned c)
  have j := Iff.intro ChooseGraphs.dependent up
  exact ⟨⟨fun h => j.mp (e.cost.mp (h.table c)),GraphSteps.extractSigned⟩,
    j,_,e,e.cost.trans j⟩

end OathKernel
