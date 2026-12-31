import OathKernel.StrategyGraph
import OathKernel.Networks

/- A stage keeps its old provider and may consult one simulation
   predicate, with first-order pre- and postprocessing. Every such stage
   uses the same binary source, varying only the supplied relation and
   entry state. The logical strength of reading that source as signed
   truth is separate from this unconditional universality. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def simulationQuery := launch true (fun y => requestAt true y.left y.right)

def GameUse (F : Operator) := ∃ r G, FirstOrderBoard r ∧ Describes 0 G ∧
  F = G ∘ together id (solvesGame r)

def MachineUse (F : Operator) := ∃ H G, Describes 0 H ∧ Describes 0 G ∧
  F = G ∘ together id (simulationQuery ∘ H)

def GameVisits : Nat → Operator → Prop
  | 0, F => Describes 0 F
  | k+1, F => ∃ G H, MachineUse G ∧ GameVisits k H ∧ F = G ∘ H

def InterpretSigned := ∀ p c x, lowerAt 1 p c x → signedWin true p true c x

variable {p : Predicate} {c x : Tree} {F G H : Operator} {k : Nat}

theorem simulation_query (p : Predicate) (c x : Tree) :
    simulationQuery p (.fork c x) ↔ signedWin true p true c x :=
  launch_exact true true Tree.left Tree.right p (.fork c x)

theorem simulation_observations (p : Predicate) (t : Tree) :
    AllObservations (enumeratedSystem (signedBoard true p) trees trees)
      (entryPoint (singletonTask (requestAt true t.left t.right))) :=
  (binary_universal ..).1

theorem simulation_native : Native true 1 1 simulationQuery :=
  launch_native true (Graph.requestAt true Graph.input.left Graph.input.right)

theorem query_depth : Describes 1 simulationQuery := by
  have f := (Graph.requestAt true Graph.input.left Graph.input.right).pair .nil
  exact (f.test (game_depth (signed_elementary true))).congr
    (fun _ _ => (binary_universal ..).2.symm)

theorem MachineUse.depth (h : MachineUse F) : Describes 1 F := by
  obtain ⟨H,G,t,a,rfl⟩ := h
  exact a.post (Describes.read.pack (query_depth.pre t))

theorem Describes.machine (u : Describes 0 F) : MachineUse F := by
  have a : Describes 0 first := Describes.read.pull (Routed.nil.pair .input)
  exact ⟨id,_,.read,u.post a,rfl⟩

theorem game_universal (F : Operator) : GameUse F ↔ MachineUse F := by
  constructor
  · rintro ⟨r,G,a,b,rfl⟩
    obtain ⟨c,e⟩ := fixed_plan
    have v : Describes 0 first := Describes.read.pull (Routed.nil.pair .input)
    have u : Describes 0 (fun p x => rest p (.fork c x)) :=
      Describes.read.pull ((Routed.constant (key 1)).pair ((Routed.constant c).pair .input))
    have eq : solvesGame r = fun p x => simulationQuery (boardCode r p) (.fork c x) :=
      op_ext (fun p x => ((simulation_query (boardCode r p) c x).trans (e.play ..)).symm)
    refine ⟨boardCode r,_,a,b.post (v.pack u),?_⟩
    rw [eq]; rfl
  rintro ⟨H,G,a,b,rfl⟩
  let r := fun p => signedBoard true (H p)
  have board : FirstOrderBoard r := Describes.post (signed_elementary true) a
  have v : Describes 0 first := Describes.read.pull (Routed.nil.pair .input)
  have f := (Graph.requestAt true Graph.input.left Graph.input.right).pair .nil
  have u := f.test (Describes.read (n := 0) |>.pull ((Routed.constant (key 1)).pair .input))
  have eq : simulationQuery ∘ H = fun p x =>
      solvesGame r p (singletonTask (requestAt true x.left x.right)) :=
    op_ext (fun _ _ => (binary_universal ..).2)
  refine ⟨r,_,board,b.post (v.pack u),?_⟩
  rw [eq]; rfl

theorem ExcludedMiddle.interpret (em : ExcludedMiddle) : InterpretSigned := by
  rintro p c x ⟨q,h,e⟩
  exact ((respects_extends ..).mpr h).signed (fun _ _ => em _) e

theorem interpret_cost : InterpretSigned ↔ ExcludedMiddle := by
  refine ⟨?_,ExcludedMiddle.interpret⟩
  intro t P
  let p := fun _ : Tree => P
  let x := Tree.fork (key 1) .nil
  have h : lowerAt 1 p (node 2 oracleCode oracleCode) x :=
    ⟨packPred zeroPred p,fun _ => .rfl,at_imp _ |>.mpr id⟩
  obtain ⟨s,u⟩ := signed_split (t _ _ _ h)
  have v := occurrence_read u rfl rfl
  rw [polarity_eq] at v
  cases s
  · exact .inr v
  exact .inl v

theorem signed_jump :
    (together id simulationQuery = jump 0) ↔ ExcludedMiddle := by
  constructor
  · intro eq
    apply interpret_cost.mp
    intro p c x e
    have u := congrFun (congrFun eq p) (.fork (key 1) (.fork c x))
    exact (simulation_query ..).mp (u.mpr e)
  intro em
  have eq : simulationQuery = fun p y => lowerAt 1 p y.left y.right := by
    apply op_ext
    intro p y
    rw [simulationQuery,launch_exact]
    exact ⟨fun h => em.graph.extension h,em.interpret _ _ _⟩
  rw [eq]; rfl

theorem game_complete (em : ExcludedMiddle) (F : Operator) :
    MachineUse F ↔ Describes 1 F := by
  refine ⟨MachineUse.depth,fun h => ?_⟩
  obtain ⟨G,t,rfl⟩ := (jump_complete 0 _).mp h
  exact ⟨id,G,.read,t,congrArg (fun z : Operator => G ∘ z) (signed_jump.mpr em).symm⟩

theorem GameVisits.upper (h : GameVisits k F) : visitClass 0 k F := by
  induction k generalizing F with
  | zero => exact (visits_exact ..).mpr (Level.zero.mpr h)
  | succ k ih =>
    obtain ⟨G,H,u,v,rfl⟩ := h
    exact visit_substitute u.depth (ih v)

theorem game_visits (em : ExcludedMiddle) (k : Nat) (F : Operator) :
    GameVisits k F ↔ visitClass 0 k F := by
  refine ⟨GameVisits.upper,?_⟩
  induction k generalizing F with
  | zero => exact fun h => Level.zero.mp (visits_upper h)
  | succ k ih =>
    intro h
    obtain ⟨G,H,u,v,rfl⟩ := (factor_stage 0 (rounds 0 k) _).mp (visits_upper h)
    exact ⟨_,_,(game_complete em _).mpr u,ih _ ((visits_exact ..).mpr v),rfl⟩

theorem games_one_name (em : ExcludedMiddle) (F : Operator) :
    (∃ k, GameVisits k F) ↔ InSyntax 1 F := by
  simp only [game_visits em,visits_exact,one_exact,height_union]

theorem game_strict (em : ExcludedMiddle) (k : Nat) :
    GameVisits (k+1) (tower (rounds 0 (k+1))) ∧
      ∀ F, GameVisits k F → ∀ p, F p ≠ tower (rounds 0 (k+1)) p :=
  ⟨(game_visits em ..).mpr (rounds_sharp ..).1,
    fun _ h => (rounds_sharp ..).2 _ h.upper⟩

end OathKernel
