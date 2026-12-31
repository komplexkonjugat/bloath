import OathKernel.SimulationStage

/- A first-order catalogue of strategy graphs is a stronger requirement
   than a first-order answer to a simulation query. Characterize that
   requirement exactly. This is a conditional collapse statement, with
   neither a computability thesis nor a choice principle assumed. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def Catalogue (U : Tree → BinaryRelation) :=
  Describes 0 (fun _ x => U x.left x.right.left x.right.right)

def GraphCodes := ∃ U, Catalogue U ∧ ∀ V, Functional V → ∃ c, U c = V
def StrategyCodes := ∃ U, Catalogue U ∧ ∀ r x, Win r x → ∃ c, StrategyGraph r x (U c)

variable {U : Tree → BinaryRelation} {c : Tree} {f g h : Tree → Tree} {F : Operator}

theorem Catalogue.atTerms (e : Catalogue U) (x : Routed f) (y : Routed g) (z : Routed h) :
    Describes 0 (fun _ i => U (f i) (g i) (h i)) :=
  Describes.pull e (x.triple y z)

theorem strategy_code_cost : StrategyCodes ↔ GraphSteps ∧ GraphCodes := by
  constructor
  · rintro ⟨U,h,e⟩
    have t : ChooseGraphs := by
      intro r x w
      obtain ⟨c,b⟩ := e r x w
      exact ⟨_,b⟩
    refine ⟨t.dependent,fun c a => U c (.fork a .nil),
      h.atTerms Routed.input.left (Routed.input.right.left.pair .nil) Routed.input.right.right,?_⟩
    intro V a
    let r : Game := fun _ i z => V i z
    have win : Win r .nil := by
      apply win_by (P := fun _ => True) _ True.intro
      intro _ _ i
      obtain ⟨z,k⟩ := a.1 i
      exact ⟨_,k,True.intro⟩
    obtain ⟨c,v,root,step⟩ := e _ _ win
    refine ⟨c,?_⟩
    funext i z
    apply propext
    constructor
    · exact step .nil _ _ _ root
    intro j
    obtain ⟨y,b⟩ := v.1 (.fork i .nil)
    exact a.2 i y z (step .nil i _ _ root b) j ▸ b
  rintro ⟨u,U,h,e⟩
  refine ⟨U,h,?_⟩
  intro r x k
  obtain ⟨v,a⟩ := signed_extraction.2.1.mpr u r x k
  obtain ⟨c,rfl⟩ := e v a.1
  exact ⟨c,a⟩

theorem Catalogue.plans (u : Catalogue U) :
    Describes 0 (fun p x => ∃ c, Plan p (fun t => U c t.left t.right) x) := by
  -- z,y,a,h,c,x are in scope.
  have z := Routed.input.left
  have y := Routed.input.right.left
  have a := Routed.input.right.right.left
  have h := Routed.input.right.right.right.left
  have c := Routed.input.right.right.right.right.left
  have x := Routed.input.right.right.right.right.right
  have b := Routed.input.left
  have y' := Routed.input.right.right.left
  have h' := Routed.input.right.right.right.right.left
  have c' := Routed.input.right.right.right.right.right.left
  have edge := (Describes.read (n := 0)).pull (y.triple a z)
  have write := u.atTerms c (a.pair h) z
  have base := (Describes.eq (n := 0) h .nil).imp (.eq y x)
  have agree := ((u.atTerms c' h' b).imp (.eq b y')).all
  exact (edge.and (write.and (base.and agree))).ex.ex.all.all.ex

theorem coded_game (e : StrategyCodes) : Describes 0 (fun p => Win (boardAt p)) := by
  obtain ⟨U,h,t⟩ := e
  apply h.plans.congr
  intro p x
  constructor
  · rintro ⟨c,a⟩
    exact a.graph.wins
  intro w
  obtain ⟨c,v⟩ := t _ _ w
  exact ⟨c,v.plan⟩

theorem coded_stage (e : StrategyCodes) (F : Operator) :
    MachineUse F ↔ Describes 0 F := by
  refine ⟨?_,Describes.machine⟩
  intro h
  obtain ⟨r,G,a,b,rfl⟩ := (game_universal ..).mpr h
  have k : Describes 0 (solvesGame r) := (coded_game e).post a
  exact b.post (Describes.read.pack k)

theorem coded_collapse (g : GraphSteps) (h : GraphCodes) (k : Nat) (F : Operator) :
    GameVisits k F ↔ Describes 0 F := by
  have e := strategy_code_cost.mpr ⟨g,h⟩
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    constructor
    · rintro ⟨G,H,a,b,rfl⟩
      exact ((coded_stage e _).mp a).post ((ih _).mp b)
    intro u
    exact ⟨id,F,Describes.read.machine,(ih _).mpr u,rfl⟩

theorem coded_gap (g : GraphSteps) (h : GraphCodes) (p : Predicate) :
    ∃ F, Native true 1 1 F ∧ ∀ k G, GameVisits k G → G p ≠ F p := by
  refine ⟨_,stack_registers (represent_at false 0 .input .input).height (by decide),?_⟩
  intro k G t j
  exact no_depth_link ((coded_collapse g h k G).mp t) p ((forced_summary ..).mpr j)

theorem definite_no_codes (a : Definite p) : ¬GraphCodes := by
  rintro ⟨U,h,e⟩
  obtain ⟨c,j⟩ := h
  have split (t : Tree) : U t t .nil ∨ ¬U t t .nil :=
    (a c (triple t t .nil)).imp (j _ _).mp (fun d q => d ((j _ _).mpr q))
  let V := fun i z => (U i i .nil ∧ z = key 1) ∨ (¬U i i .nil ∧ z = .nil)
  have good : Functional V := by
    constructor
    · intro i
      rcases split i with u|u
      · exact ⟨_,.inl ⟨u,rfl⟩⟩
      exact ⟨_,.inr ⟨u,rfl⟩⟩
    rintro i y z (⟨a,rfl⟩|⟨a,rfl⟩) (⟨b,rfl⟩|⟨b,rfl⟩) <;> first | rfl | contradiction
  obtain ⟨i,k⟩ := e V good
  have no : ¬U i i .nil := by
    intro t
    have v : V i .nil := (congrArg (fun f => f i .nil) k).mp t
    rcases v with ⟨_,m⟩|⟨m,_⟩
    · contradiction
    exact m t
  exact no ((congrArg (fun f => f i .nil) k).mpr (Or.inr ⟨no,rfl⟩))

end OathKernel
