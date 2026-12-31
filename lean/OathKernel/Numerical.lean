import OathKernel.Units
import OathKernel.Readout
import OathKernel.Expressions

/- The primitive recursive maps on finite products of natural numbers.
   The proof constructs expression rows, not a new inference principle.
   Only the last, conditional clause of the representation result refers
   to the fixed-size transmission format. -/
namespace OathKernel

set_option backward.match.sparseCases false

inductive Shape where
  | num
  | pair (left right : Shape)

def Shape.Data : Shape → Type
  | .num => Nat
  | .pair a b => a.Data × b.Data

def Shape.encode : (a : Shape) → a.Data → Tree
  | .num, n => units n
  | .pair a b, x => .fork (a.encode x.1) (b.encode x.2)

theorem Shape.injective (a : Shape) (x y : a.Data) (h : a.encode x = a.encode y) : x = y := by
  induction a with
  | num =>
    have eq := congrArg width h
    exact (width_units x).symm.trans (eq.trans (width_units y))
  | pair a b left right =>
    rcases x with ⟨l, r⟩
    rcases y with ⟨u, v⟩
    have eq : (a.encode l).fork (b.encode r) = (a.encode u).fork (b.encode v) := h
    exact Prod.ext (left l u (Tree.fork.inj eq).1) (right r v (Tree.fork.inj eq).2)

def iteration {X Y : Type} (z : X → Y) (s : Nat × (X × Y) → Y) (x : X) : Nat → Y
  | 0 => z x
  | n+1 => s (n, x, iteration z s x n)

inductive Primitive : {a b : Shape} → (a.Data → b.Data) → Prop where
  | ident {a : Shape} : Primitive (a := a) (b := a) id
  | zero {a : Shape} : Primitive (a := a) (b := .num) (fun _ => (0 : Nat))
  | next : Primitive (a := .num) (b := .num) Nat.succ
  | first {a b : Shape} : Primitive (a := .pair a b) (b := a) Prod.fst
  | second {a b : Shape} : Primitive (a := .pair a b) (b := b) Prod.snd
  | both {a b c : Shape} {f : a.Data → b.Data} {g : a.Data → c.Data} :
      Primitive f → Primitive g → Primitive (a := a) (b := .pair b c) (fun x => (f x, g x))
  | compose {a b c : Shape} {f : a.Data → b.Data} {g : b.Data → c.Data} :
      Primitive f → Primitive g → Primitive (a := a) (b := c) (fun x => g (f x))
  | loop {a b : Shape} {z : a.Data → b.Data} {s : Nat × (a.Data × b.Data) → b.Data} :
      Primitive z → Primitive (a := .pair .num (.pair a b)) (b := b) s →
      Primitive (a := .pair .num a) (b := b) (fun x => iteration z s x.2 x.1)

def Expressible (f : Tree → Tree) := ∀ g, Built g → Built (fun ρ => f (g ρ))

def Represents {a b : Shape} (f : a.Data → b.Data) :=
  ∃ h, Expressible h ∧ ∀ x, h (a.encode x) = b.encode (f x)

def loopStep (s : Tree → Tree) (w : Tree) :=
  Tree.fork w.right.right.left (s (.fork w.left.right w.right.right))

def runLoop (z s : Tree → Tree) (x : Tree) :=
  (Tree.fold (.fork x.right (z x.right)) (loopStep s) x.left).right

theorem loop_expr {z s : Tree → Tree} (base : Expressible z) (step : Expressible s) :
    Expressible (runLoop z s) := by
  intro g input
  have pair := built_right (built_right built_input)
  have body : Built (fun ρ => loopStep s (ρ.1 0)) :=
    built_fork (built_left pair) (step _ (built_fork (built_right (built_left built_input)) pair))
  exact built_right (built_fold (built_left input)
    (built_fork (built_right input) (base _ (built_right input))) body)

variable {a b : Shape} {z : a.Data → b.Data} {s : Nat × (a.Data × b.Data) → b.Data}
  {Z S : Tree → Tree}

theorem loop_value (zero : ∀ x, Z (a.encode x) = b.encode (z x))
    (step : ∀ n x y, S (.fork (units n) (.fork (a.encode x) (b.encode y))) = b.encode (s (n,x,y)))
    (x : a.Data) (n : Nat) :
    Tree.fold (.fork (a.encode x) (Z (a.encode x))) (loopStep S) (units n) =
      .fork (a.encode x) (b.encode (iteration z s x n)) := by
  induction n with
  | zero => exact congrArg (Tree.fork (a.encode x)) (zero x)
  | succ n ih =>
    rw [units, Tree.fold, ih]
    exact congrArg (Tree.fork (a.encode x)) (step n x _)

theorem primitive_expr {f : a.Data → b.Data} (h : Primitive f) : Represents f := by
  induction h with
  | ident => exact ⟨id, fun _ hg => hg, fun _ => rfl⟩
  | zero => exact ⟨fun _ => .nil, fun _ _ => built_zero, fun _ => rfl⟩
  | next => exact ⟨fun x => .fork .nil x, fun _ y => built_fork built_zero y, fun _ => rfl⟩
  | first => exact ⟨Tree.left, fun _ y => built_left y, fun _ => rfl⟩
  | second => exact ⟨Tree.right, fun _ y => built_right y, fun _ => rfl⟩
  | both _ _ l r =>
    obtain ⟨F, p, left⟩ := l
    obtain ⟨G, q, right⟩ := r
    refine ⟨fun x => .fork (F x) (G x), fun _ y => built_fork (p _ y) (q _ y), ?_⟩
    intro x
    exact congr (congrArg Tree.fork (left x)) (right x)
  | compose _ _ l r =>
    obtain ⟨F, p, first⟩ := l
    obtain ⟨G, q, second⟩ := r
    refine ⟨fun x => G (F x), fun _ y => q _ (p _ y), ?_⟩
    intro x
    exact (congrArg G (first x)).trans (second _)
  | @loop a b z s _ _ l r =>
    obtain ⟨F, p, first⟩ := l
    obtain ⟨G, q, step⟩ := r
    refine ⟨runLoop F G, loop_expr p q, ?_⟩
    rintro ⟨n, x⟩
    exact congrArg Tree.right (loop_value (z := z) (s := s) (S := G) first
      (fun i a b => step (i,a,b)) x n)

theorem representation {f : a.Data → b.Data} (h : Primitive f) :
    ∃ rs v i, readNodes #[] rs = some (v, []) ∧ value v i = true ∧
      (∀ r ∈ rs, Simple r) ∧
      (∀ ω (ρ : Env) x, ρ.1 0 = a.encode x → (semantics rs ω i ρ).1 = b.encode (f x)) ∧
      (rs.length ≤ cap → decode (statement rs) = some rs) := by
  obtain ⟨F, p, good⟩ := primitive_expr h
  obtain ⟨rs, v, i, w, meaning⟩ := p _ built_input #[]
  refine ⟨rs, v, i, w.read, meaning.data, w.simple, ?_, ?_⟩
  · intro ω ρ x input
    have m : Model ω v (semantics rs ω) := (interpret_model (empty_model ω) w.read).1
    rw [meaning.eval .nil m, input, good]
  · intro small
    exact framing.mpr ⟨w.small (by rw [Array.size_empty, Nat.zero_add]; exact small), rfl⟩

end OathKernel
