import OathKernel.Expressiveness.GenericRel

/- A fiber is a relation on (index, value). Transport changes the index
   and retains the very same tree as the value. Based paths store the
   two endpoints; validity checks their equality independently. -/
namespace OathKernel.Expressiveness.Paths

open Wire
set_option backward.match.sparseCases false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Fiber (B : Predicate) (i a : Tree) := B (.fork i a)
def Member (B : Predicate) (u : Tree) :=
  u = .fork u.left u.right ∧ Fiber B u.left u.right

-- ∀ u v a, u = v → ((left u = left v ∧ right u = right v) ∧
--                    (B(left u,a) → B(left v,a))).
-- The final implication consumes the first projection equality. In
-- particular, the value a is independent of both input pairs.
def witness : Witness :=
  close [
    variableAt 0, variableAt 1, variableAt 2, equal 2 3, -- 2..5
    lhs 2, lhs 3, equal 6 7, rhs 2, rhs 3, equal 9 10, -- 6..11
    pair 6 4, atom 12 0, pair 7 4, atom 14 0, implies 13 15, -- 12..16
    both 8 11, both 17 16, implies 5 18, allOf 19 2, allOf 20 1, allOf 21 0] 22 [
    both 1 5, both 23 13, variableAt 3, pair 25 4, atom 26 0, -- 23..27
    -- Plug u and v into the same two projection contexts.
    plug 2 2 0 2, liftPlug 6 6 0, liftPlug 9 9 0,
    plug 2 3 0 3, liftPlug 6 7 3, liftPlug 9 10 3,
    -- Plug their left projections into the indexed predicate.
    plug 25 6 3 6, plug 4 4 3 6, liftPlug 26 12 6 7, liftPlug 27 13 8,
    plug 25 7 3 7, plug 4 4 3 7, liftPlug 26 14 10 11, liftPlug 27 15 12,
    {op := 39, a := 23, b := 5},
    {op := 55, a := 23, b := 8, e := 1, f := 4},
    {op := 55, a := 23, b := 11, e := 2, f := 5},
    {op := 65, a := 23, b := 17, c := 1, d := 2},
    {op := 39, a := 24, b := 23}, {op := 64, a := 24, b := 8, c := 4, d := 1},
    {op := 39, a := 24, b := 13}, {op := 69, a := 24, b := 15, c := 5, d := 6, e := 9, f := 13},
    {op := 52, a := 23, b := 16, c := 7, e := 13}, {op := 65, a := 23, b := 18, c := 3, d := 8},
    {op := 52, a := 1, b := 19, c := 9, e := 5},
    generalize 20 10 2, generalize 21 11 1, generalize 22 12 0] 13

theorem replay : witness.Replays := by decide +kernel

theorem projections (B : Predicate) (u v a : Tree) (eq : u = v) :
    (u.left = v.left ∧ u.right = v.right) ∧ (Fiber B u.left a → Fiber B v.left a) :=
  Witness.sound replay (fun _ => B) (plain fun _ => .nil) True.intro u v a eq

theorem transport {B : Predicate} {i j a : Tree} (p : i = j) (h : Fiber B i a) :
    Fiber B j a :=
  (projections B (.fork i a) (.fork j a) a (congrArg (fun x => Tree.fork x a) p)).2 h

def point (x y : Tree) := Tree.fork y (.fork x y)
def Based (x u : Tree) := ∃ y, x = y ∧ u = point x y

theorem based_point {x y : Tree} : Based x (point x y) ↔ x = y := by
  constructor
  · rintro ⟨z, p, q⟩
    exact p.trans (congrArg Tree.left q.symm)
  exact fun p => ⟨y, p, rfl⟩

theorem contraction {x u : Tree} (h : Based x u) : point x x = u := by
  obtain ⟨y, eq, rfl⟩ := h
  -- The whole based pair varies with the index, including its endpoint record.
  exact transport (B := fun t => t.right = point x t.left) (a := point x x) eq rfl

def Transported (B : Predicate) (i j a : Tree) :=
  i = j ∧ Fiber B i a ∧ Fiber B j a

-- A section can be partial. At any two equal indices where it returns,
-- the transported value is still in the destination fiber and is the
-- unique result there. The parameter is fixed across the transport.
theorem apd {B f : Predicate} {p i j a b : Tree}
    (unique : GenericRel.Functional f)
    (typed : ∀ x v, GenericRel.Edge f p x v → Fiber B x v)
    (eq : i = j) (left : GenericRel.Edge f p i a) (right : GenericRel.Edge f p j b) :
    Transported B i j a ∧ a = b := by
  have moved : GenericRel.Edge f p j a :=
    transport (B := fun t => GenericRel.Edge f p t.left t.right) (a := a) eq left
  exact ⟨⟨eq, typed i a left, typed j a moved⟩, unique p j a b moved right⟩

-- Membership rules out nil, whose two projections alone would also
-- coincide with those of fork nil nil. The witness is the common index.
def PairPath (B : Predicate) (u v : Tree) :=
  ∃ i, Transported B u.left i u.right ∧ i = v.left ∧ u.right = v.right

theorem pair_path {B : Predicate} {u v : Tree} (hu : Member B u) (hv : Member B v) :
    u = v ↔ PairPath B u v := by
  constructor
  · intro eq
    obtain ⟨⟨l, r⟩, moveValue⟩ := projections B u v u.right eq
    exact ⟨v.left, ⟨l, hu.2, moveValue hu.2⟩, rfl, r⟩
  rintro ⟨i, ⟨l, _, _⟩, e, r⟩
  exact hu.1.trans ((congr (congrArg Tree.fork (l.trans e)) r).trans hv.1.symm)

end OathKernel.Expressiveness.Paths
