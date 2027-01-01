import OathKernel.Expressiveness.Witness

/- An operation is a relation on ((parameter, argument), result).
   No function value or typing judgement occurs in the object language.
   The two relation symbols range over the consumer's whole interpretation. -/
namespace OathKernel.Expressiveness.GenericRel

open Wire
set_option backward.match.sparseCases false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Edge (R : Predicate) (p x y : Tree) := R (.fork (.fork p x) y)
def Domain (R : Predicate) (p x : Tree) := ∃ y, Edge R p x y
def Image (R : Predicate) (p y : Tree) := ∃ x, Edge R p x y
def Functional (R : Predicate) :=
  ∀ p x y z, Edge R p x y → Edge R p x z → y = z

def compose (R S : Predicate) : Predicate
  | .fork (.fork p x) z => ∃ y, Edge R p x y ∧ Edge S p y z
  | _ => False

def graph (f : Tree → Tree → Option Tree) : Predicate
  | .fork (.fork p x) y => f p x = some y
  | _ => False

-- ∀ p x y z, R(p,x,y) ∧ S(p,y,z) → ∃ t, R(p,x,t) ∧ S(p,t,z).
-- Row 50 substitutes the same intermediate tree on both sides.
def witness : Witness :=
  close [
    variableAt 0, variableAt 1, variableAt 2, variableAt 3, variableAt 4, -- 2..6
    pair 2 3, pair 7 4, atom 8 0, pair 2 4, pair 10 5, atom 11 1, both 9 12, -- 7..13
    pair 7 6, atom 14 0, pair 2 6, pair 16 5, atom 17 1, both 15 18, -- 14..19
    {op := 14, a := 19, b := 4}, implies 13 20,
    allOf 21 3, allOf 22 2, allOf 23 1, allOf 24 0] 25 [
    both 1 13, -- 26
    plug 6 4 4 4, plug 7 7 4 4, liftPlug 14 8 1 0, liftPlug 15 9 2,
    plug 2 2 4 4, liftPlug 16 10 4 0, plug 5 5 4 4, liftPlug 17 11 5 6,
    liftPlug 18 12 7, liftPlug 19 13 3 8,
    {op := 39, a := 26, b := 13}, {op := 50, a := 26, b := 20, e := 9},
    {op := 52, a := 1, b := 21, c := 1, e := 13},
    generalize 22 2 3, generalize 23 3 2, generalize 24 4 1, generalize 25 5 0] 6

theorem replay : witness.Replays := by decide +kernel

structure Start where
  param : Tree
  input : Tree
  mid : Tree
  output : Tree

def world (R S : Predicate) : Relations := fun k => if k = 0 then R else S

def job (subject : Subject) (R S : Predicate) : Job Start where
  expected := subject
  consumerPin := witness.pin
  root := witness.rows
  η := world R S
  permitted := fun _ => False
  required := fun s => Edge R s.param s.input s.mid ∧ Edge S s.param s.mid s.output
  represents := fun s ρ => ρ = plain fun i =>
    match i with
    | 0 => s.param
    | 1 => s.input
    | 2 => s.mid
    | _ => s.output
  correct := fun a s => a = subject ∧ Edge (compose R S) s.param s.input s.output

variable {R S : Predicate} {p x y z : Tree} {subject : Subject}

theorem covered : Job.Coverage (job subject R S) := by
  intro s _
  exact ⟨_, rfl, True.intro⟩

theorem adequate : Job.Adequacy (job subject R S) := by
  intro s ρ edges _ _ conclusion
  change ∀ p x y z, Edge R p x y ∧ Edge S p y z → Edge (compose R S) p x z at conclusion
  exact ⟨rfl, conclusion s.param s.input s.mid s.output edges⟩

theorem accepted (live : ∃ s, (job subject R S).required s) :
    ∃ e, Job.Accepted (job subject R S) subject witness.ticks witness.pin witness.payload e := by
  obtain ⟨s, req⟩ := live
  obtain ⟨ρ, rep, premise⟩ := covered s req
  obtain ⟨e, check, rows, empty⟩ := Witness.checked replay
  exact ⟨e, check, ⟨rfl, rfl, rows⟩, ⟨s, ρ, req, rep, premise⟩, covered, adequate,
    Job.noResidual _ empty⟩

theorem compose_intro (a : Subject) (left : Edge R p x y) (right : Edge S p y z) :
    Edge (compose R S) p x z := by
  let start : Start := ⟨p, x, y, z⟩
  have req : (job a R S).required start := ⟨left, right⟩
  obtain ⟨_, h⟩ := accepted (subject := a) (R := R) (S := S) ⟨start, req⟩
  obtain ⟨_, _, _, _, _, _, correct⟩ := Job.consumer_sound h
  exact (correct start req).2

theorem domain_compose :
    Domain (compose R S) p x ↔ ∃ y, Edge R p x y ∧ Domain S p y := by
  constructor
  · rintro ⟨z, y, a, b⟩
    exact ⟨y, a, z, b⟩
  rintro ⟨y, a, z, b⟩
  exact ⟨z, y, a, b⟩

theorem image_compose :
    Image (compose R S) p z ↔ ∃ y, Image R p y ∧ Edge S p y z := by
  constructor
  · rintro ⟨x, y, a, b⟩
    exact ⟨y, ⟨x, a⟩, b⟩
  rintro ⟨y, ⟨x, a⟩, b⟩
  exact ⟨x, y, a, b⟩

theorem functional_compose (r : Functional R) (s : Functional S) : Functional (compose R S) := by
  rintro p x a b ⟨y, first, left⟩ ⟨z, second, right⟩
  cases r p x y z first second
  exact s p y a b left right

theorem graph_functional (f : Tree → Tree → Option Tree) : Functional (graph f) :=
  fun _ _ _ _ h g => Option.some.inj (Eq.trans (show f _ _ = _ from h).symm g)

theorem graph_compose (f g : Tree → Tree → Option Tree) :
    Edge (compose (graph f) (graph g)) p x z ↔ (f p x).bind (g p) = some z :=
  Option.bind_eq_some_iff.symm

-- The two branch results of the sampled Blood advance function are
-- computed first, then selected by the phase-zero test. Relate this
-- decomposition to both sides of the actual pinned early-return edit.
open Job.Advance in
theorem advance (s : Input) :
    let phase := Tree.fork ((env s).1 0) ((env s).1 2)
    let branches := graph fun p lock =>
      some (.fork (lock.select one .nil) (p.right.select one leave))
    let pick := graph fun p b => some (p.left.select b.left b.right)
    ∃ v, Edge (compose branches pick) phase ((env s).1 1) v ∧
      output v = original s ∧ output v = candidate s := by
  refine ⟨result (env s), ?_, (model s).symm, (model s).symm.trans (replacement s)⟩
  apply compose_intro Job.Advance.subject (y := .fork (((env s).1 1).select one .nil)
    (((env s).1 2).select one leave)) <;> rfl

end OathKernel.Expressiveness.GenericRel
