import OathKernel.Expressiveness.Collections

/- A continuation is a tree saved at a call. Its interpreter gets the
   saved tree and the actual reply. Both the called state and the resumed
   state have the caller's frame and a strictly smaller rank. A backedge
   needs just the second state. Fuel bounds depth, not total work. -/
namespace OathKernel.Expressiveness.Continuations

open Collections Wire
set_option backward.match.sparseCases false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

-- F(x) folds a tree to its unary right-spine length. The step argument
-- is (input,(left result,right result)), so its right-right projection
-- is the recursive result for the tail.
private def foldAt (x : Nat) : Row := {op := 6, a := x, c := 6, d := 2}

-- Substitute for x in A → P(F(x)). Neither A nor the step mentions x.
private def motivePlugs (arg dst start : Nat) : List Row :=
  [plug 2 arg 0 arg, plug 0 0 0 arg, plug 6 6 0 arg,
   liftPlug 7 dst start (start+1) (start+2), liftPlug 8 (dst+1) (start+3),
   plug 16 16 0 arg, liftPlug 17 (dst+2) (start+5) (start+4)]

-- ∀ x, (P(nil) ∧ ∀ k, P(k) → P(fork nil k)) → P(F(x)).
-- P is interpreted at the consumer, with no imported fact about it.
-- The fork proof uses the right induction hypothesis, instantiates
-- progress at F(y), and transports the result over the fold equation.
def witness : Witness :=
  close [
    variableAt 0, variableAt 2, rhs 3, rhs 4, pair 0 5, foldAt 2, atom 7 0, -- 2..8
    atom 0 0, variableAt 3, atom 10 0, pair 0 10, atom 12 0, -- 9..13
    implies 11 13, allOf 14 3, both 9 15, implies 16 8, allOf 17 0] 18 (
    [variableAt 1, pair 2 19, -- 19, 20
     foldAt 0, atom 21 0, implies 16 22, foldAt 19, atom 24 0, implies 16 25, -- 21..26
     foldAt 20, atom 27 0, implies 16 28, both 17 26, both 1 16, both 30 16, -- 27..32
     equal 21 0, equal 0 21, pair 7 24, pair 20 35, rhs 36, rhs 37, pair 0 38, -- 33..39
     equal 27 39, equal 37 35, rhs 35, equal 38 42, equal 42 24, equal 38 24, -- 40..45
     equal 0 0, pair 0 24, equal 39 47, equal 27 47, equal 47 27, atom 47 0, implies 25 51] ++
    motivePlugs 0 21 0 ++ motivePlugs 19 24 7 ++ motivePlugs 20 27 14 ++ [
     -- P(nil) to P(F(nil)); the progress instance at F(y).
     plug 10 0 3 0, liftPlug 11 9 21, plug 10 21 3 21, liftPlug 11 22 23,
     plug 10 24 3 24, liftPlug 11 25 25, plug 0 0 3 24, liftPlug 12 47 27 25,
     liftPlug 13 51 28, liftPlug 14 52 26 29,
     -- Unfold with the actual tuple, then reduce its two projections.
     plug 3 36 2 36, liftPlug 4 37 31, liftPlug 5 38 32, plug 0 0 2 36, liftPlug 6 39 34 33,
     plug 3 37 2 37, liftPlug 4 38 36, plug 3 35 2 35, liftPlug 4 42 38,
     plug 10 47 3 47, liftPlug 11 51 40, plug 10 27 3 27, liftPlug 11 28 42,
     -- Base: fold nil reduces to nil.
     {op := 39, a := 31, b := 16}, {op := 39, a := 16, b := 9},
     {op := 64, a := 31, b := 9, d := 1}, {op := 38, a := 31, b := 33},
     {op := 53, a := 31, b := 34, c := 3}, {op := 69, a := 31, b := 22, c := 4, d := 2, e := 22, f := 24},
     {op := 52, a := 1, b := 23, c := 5, e := 16},
     -- Fork: derive P(F(y)) and P(succ(F(y))) under A.
     {op := 39, a := 32, b := 30}, {op := 39, a := 30, b := 26},
     {op := 64, a := 32, b := 26, c := 7, d := 8}, {op := 39, a := 32, b := 16},
     {op := 67, a := 32, b := 25, c := 9, d := 10}, {op := 39, a := 16, b := 15},
     {op := 64, a := 32, b := 15, c := 10, d := 12}, {op := 49, a := 32, b := 52, c := 13, e := 30},
     {op := 67, a := 32, b := 51, c := 14, d := 11},
     -- F(fork x y) = succ(F(y)), with the plug for rule 38 at index 35.
     {op := 38, a := 32, b := 40, e := 35}, {op := 38, a := 32, b := 41},
     {op := 55, a := 32, b := 43, c := 17, e := 37, f := 39}, {op := 38, a := 32, b := 44},
     {op := 68, a := 32, b := 45, c := 18, d := 19}, {op := 36, a := 32, b := 46},
     {op := 71, a := 32, b := 48, c := 21, d := 20}, {op := 68, a := 32, b := 49, c := 16, d := 22},
     {op := 53, a := 32, b := 50, c := 23},
     {op := 69, a := 32, b := 28, c := 24, d := 15, e := 41, f := 43},
     {op := 52, a := 30, b := 29, c := 25, e := 16},
     {op := 70, a := 13, b := 17, c := 6, d := 26, e := 6, f := 20},
     generalize 18 27 0]) 28

theorem replay : witness.Replays := by decide +kernel

theorem spine_induction (P : Predicate) (base : P .nil)
    (step : ∀ k, P k → P (.fork .nil k)) (x : Tree) : P (sizeOfSpine x) :=
  Witness.sound replay (fun _ => P) (plain fun _ => .nil) True.intro x ⟨base, step⟩

-- First-order control records. Unrecognized tags and exhausted
-- continuations have no successful exit.
inductive Command where
  | stop (value : Tree)
  | back (state : Tree)
  | call (state saved : Tree)
  | abort

def Command.encode : Command → Tree
  | .stop v => .fork .nil v
  | .back t => .fork (.fork .nil .nil) t
  | .call t k => .fork (.fork (.fork .nil .nil) .nil) (.fork t k)
  | .abort => .nil

def decode : Tree → Command
  | .fork .nil v => .stop v
  | .fork (.fork .nil .nil) t => .back t
  | .fork (.fork (.fork .nil .nil) .nil) (.fork t k) => .call t k
  | _ => .abort

theorem decode_encode (c : Command) : decode c.encode = c := by cases c <;> rfl

structure Machine where
  dispatch : Tree → Tree
  resume : Tree → Tree
  invariant : Predicate
  measure : Tree → Tree
  post : Predicate

namespace Machine

def action (m : Machine) (s : Tree) := decode (m.dispatch s)
def rank (m : Machine) (s : Tree) := length (m.measure s)
def Valid (m : Machine) (s : Tree) := s = .fork s.left s.right ∧ m.invariant s
def Delivers (m : Machine) (s v : Tree) :=
  v = .fork v.left s.right ∧ m.post (.fork s v)

def run (m : Machine) : Nat → Tree → Option Tree
  | 0, _ => none
  | n+1, s =>
    match m.action s with
    | .abort => none
    | .stop v => some (.fork v s.right)
    | .back t => m.run n t
    | .call t k => (m.run n t).bind fun v => m.run n (m.resume (.fork k v))

-- Resume is enabled only with a reply satisfying the callee's postcondition.
def Edge (m : Machine) (s t : Tree) :=
  m.action s = .back t ∨ (∃ k, m.action s = .call t k) ∨
    ∃ u k v, m.action s = .call u k ∧ m.Delivers u v ∧ t = m.resume (.fork k v)

-- These are local obligations on records and replies. They mention
-- neither an evaluator nor the existence of a terminating computation.
structure Progress (m : Machine) : Prop where
  live : ∀ s, m.Valid s → m.action s ≠ .abort
  descend : ∀ s t, m.Valid s → m.Edge s t →
    m.Valid t ∧ t.right = s.right ∧ m.rank t < m.rank s
  stop : ∀ s v, m.Valid s → m.action s = .stop v → m.post (.fork s (.fork v s.right))
  back : ∀ s t v, m.Valid s → m.action s = .back t → m.Delivers t v → m.post (.fork s v)
  call : ∀ s t k v w, m.Valid s → m.action s = .call t k → m.Delivers t v →
    m.Delivers (m.resume (.fork k v)) w → m.post (.fork s w)

def Path (m : Machine) : Nat → Tree → Tree → Prop
  | 0, s, t => s = t
  | n+1, s, t => ∃ u, m.Edge s u ∧ m.Path n u t

variable {m : Machine} {s t v w : Tree} {n i j : Nat}

theorem invariant_preserved (ok : m.Progress) (valid : m.Valid s) (path : m.Path n s t) :
    m.Valid t ∧ t.right = s.right ∧ m.rank t + n ≤ m.rank s := by
  induction n generalizing s with
  | zero =>
    change s = t at path
    subst t
    exact ⟨valid, rfl, Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨u, edge, rest⟩ := path
    obtain ⟨next, frame, lt⟩ := ok.descend s u valid edge
    obtain ⟨last, same, bound⟩ := ih next rest
    exact ⟨last, same.trans frame, Nat.le_trans (Nat.succ_le_succ bound) lt⟩

def Completes (m : Machine) (fuel : Nat) (s : Tree) :=
  ∃ v, m.run fuel s = some v ∧ m.Delivers s v

theorem step (ok : m.Progress) (valid : m.Valid s)
    (smaller : ∀ u, m.Edge s u → m.Completes n u) : m.Completes (n+1) s := by
  unfold Completes
  rw [run]
  cases a : m.action s with
  | abort => exact False.elim (ok.live s valid a)
  | stop v => exact ⟨_, rfl, rfl, ok.stop s v valid a⟩
  | back u =>
    have edge : m.Edge s u := .inl a
    obtain ⟨out, done, reply⟩ := smaller u edge
    have frame := (ok.descend s u valid edge).2.1
    exact ⟨out, done, reply.1.trans (congrArg (Tree.fork out.left) frame), ok.back s u out valid a reply⟩
  | call u k =>
    obtain ⟨out, done, reply⟩ := smaller u (.inr (.inl ⟨k, a⟩))
    have edge : m.Edge s (m.resume (.fork k out)) := .inr (.inr ⟨u, k, out, a, reply, rfl⟩)
    obtain ⟨last, resumed, result⟩ := smaller _ edge
    have frame := (ok.descend s _ valid edge).2.1
    exact ⟨last, Option.bind_eq_some_iff.mpr ⟨out, done, resumed⟩,
      result.1.trans (congrArg (Tree.fork last.left) frame), ok.call s u k out last valid a reply result⟩

-- Instantiate the checked induction formula with a unary relation on
-- encoded rank bounds. The state and available depth vary independently.
def Level (m : Machine) (k : Tree) :=
  ∀ s, m.Valid s → m.rank s ≤ length k → ∀ n, length k < n → m.Completes n s

theorem base (ok : m.Progress) : m.Level .nil := by
  intro s valid bound n room
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ n =>
    apply step ok valid
    intro u edge
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (ok.descend s u valid edge).2.2 bound))

theorem advance (ok : m.Progress) (k : Tree) (prev : m.Level k) : m.Level (.fork .nil k) := by
  intro s valid bound n room
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ n =>
    apply step ok valid
    intro u edge
    obtain ⟨next, _, lt⟩ := ok.descend s u valid edge
    exact prev u next (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound)) n
      (Nat.lt_of_succ_lt_succ room)

theorem bounded (ok : m.Progress) (valid : m.Valid s) (enough : m.rank s < n) :
    m.Completes n s := by
  have level := spine_induction m.Level (base ok) (advance ok) (m.measure s)
  unfold Level at level
  rw [size_exact, length_unary] at level
  exact level s valid (Nat.le_refl _) n enough

theorem termination (ok : m.Progress) (valid : m.Valid s) :
    ∃ n v, m.run n s = some v ∧ m.Delivers s v :=
  ⟨m.rank s + 1, bounded ok valid (Nat.lt_succ_self _)⟩

-- Even an earlier exit, below the sufficient rank bound, agrees with
-- every other successful depth. No functionality assumption on post.
theorem exit_agreement (l : m.run i s = some v) (r : m.run j s = some w) : v = w := by
  induction i generalizing s j v w with
  | zero => contradiction
  | succ i ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      rw [run] at l r
      cases a : m.action s <;> rw [a] at l r
      · exact Option.some.inj (l.symm.trans r)
      · exact ih l r
      · obtain ⟨x, p, left⟩ := Option.bind_eq_some_iff.mp l
        obtain ⟨y, q, right⟩ := Option.bind_eq_some_iff.mp r
        cases ih p q
        exact ih left right
      contradiction

theorem every_exit (ok : m.Progress) (valid : m.Valid s) (done : m.run n s = some v) :
    m.Delivers s v := by
  obtain ⟨_, _, run, post⟩ := termination ok valid
  exact exit_agreement run done ▸ post

-- Two implementations may have unrelated ranks, frames and depths.
-- A common observation fixes their returned values, leaving frames private.
theorem equal_runs {other : Machine} {value : Tree}
    (left : m.Progress) (right : other.Progress) (a : m.Valid s) (b : other.Valid t)
    (l : ∀ r, m.post (.fork s r) → r.left = value)
    (r : ∀ r, other.post (.fork t r) → r.left = value) :
    ∃ i j, m.run i s = some (.fork value s.right) ∧
      other.run j t = some (.fork value t.right) := by
  obtain ⟨i, u, x, frame, p⟩ := termination left a
  obtain ⟨j, v, y, keep, q⟩ := termination right b
  rw [l u p] at frame
  rw [r v q] at keep
  exact ⟨i, j, x.trans (congrArg some frame), y.trans (congrArg some keep)⟩

end Machine
end OathKernel.Expressiveness.Continuations
