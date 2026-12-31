import OathKernel.Service
import OathKernel.Queries

/- The history service itself tests the expressive power of indexed
   invariant families. We compare exact relations, including snapshots
   outside the runs starting from empty history. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
open Tree

variable {u v : List Nat} {F C : Operator} {p R : Predicate}

def permitted (z : Tree) :=
  z.right.right = .nil ∨ flag z.left.left = z.left.left

def admitState (A : Predicate) (z : Tree) :=
  z.left = z.right.left ∧ (permitted z ∨ A z.right.right.right)

def sampleState (x : Tree) :=
  let a := Tree.fork (key 2) .nil
  Tree.fork a (.fork a (.fork .nil x))

theorem sample_route : Routed sampleState := by
  have a := Routed.constant (.fork (key 2) .nil)
  exact a.pair (a.pair (Routed.nil.pair .input))

theorem sample_exact (A : Predicate) (x : Tree) : admitState A (sampleState x) ↔ A x := by
  refine ⟨?_,fun h => ⟨rfl,.inr h⟩⟩
  rintro ⟨_,(a|a)|h⟩
  · contradiction
  · have e : Tree.nil = .fork .nil .nil := congrArg Tree.left a
    contradiction
  exact h

theorem admit_coupling (A : Predicate) (ω : Relations) : ServiceCoupling ω (admitState A) := by
  intro r x t
  refine ⟨⟨rfl,.inl (.inl rfl)⟩,?_⟩
  rintro ⟨eq,_⟩
  change x = t.left at eq
  subst x
  have next : admitState A (.fork (ripple r) (save r t)) := by
    refine ⟨ripple_shift _,.inl (.inr ?_)⟩
    change flag (ripple r).left = (ripple r).left
    rw [ripple_shift]
    cases r with
    | nil => rfl
    | fork a b => rw [shift_cons]; cases a <;> rfl
  exact ⟨rfl,fun h => ⟨h,next⟩,fun h => ⟨h,next⟩⟩

theorem admit_level (a : Level u F) : Level u (admitState ∘ F) := by
  have h := Graph.input.left.left
  have r : Level u (fun _ z => flag z.left.left = z.left.left) :=
    ((h.select .nil (.constant highBit)).same h).slice (Nat.zero_le _) _ _
  exact (Slice.eq Routed.input.left Routed.input.right.left).and
    (((Slice.eq Routed.input.right.right .nil).or r).or
      (a.pull Routed.input.right.right.right))

def catalogued (C : Operator) (p : Predicate) (c : Tree) := query (C p) c

def ValidFamily (C : Operator) :=
  ∀ ω c, ServiceCoupling ω (catalogued C (ω 0) c)

def Serves (u : List Nat) (C : Operator) (p : Predicate) :=
  ∀ F, Level u F → (∀ ω, ServiceCoupling ω (F (ω 0))) →
    ∃ c, ∀ x t, catalogued C p c (.fork x t) ↔ F p (.fork x t)

theorem catalogue_miss (a : Level u C) :
    ∃ F, Level u F ∧ (∀ ω, ServiceCoupling ω (F (ω 0))) ∧
      ∀ p c, ¬(catalogued C p c (sampleState c) ↔ F p (sampleState c)) := by
  have h : Level u (fun z x => ¬catalogued C z x (sampleState x)) :=
    (a.pull (Routed.input.pair sample_route)).imp .bot
  refine ⟨_,admit_level h,fun ω => admit_coupling _ ω,?_⟩
  intro z c e
  have f : catalogued C z c (sampleState c) ↔ ¬catalogued C z c (sampleState c) :=
    e.trans (sample_exact ..)
  have n : ¬catalogued C z c (sampleState c) := fun y => f.mp y y
  exact n (f.mpr n)

/- Close an arbitrary code under the obligation that, if it was already
   a valid coupling, we keep it exactly. The greatest coupling gives a
   bound even when validity of the code is undecided. -/
def Stable (p R : Predicate) :=
  (∀ x, R (.fork x (history x))) ∧
  (∀ x t, R (.fork x t) → x = t.left ∧
    ∀ r, p (.fork x r) → R (.fork (shift r) (save r t)))

theorem stable_iff (ω : Relations) (R : Predicate) :
    Stable (ω 0) R ↔ ServiceCoupling ω R := by
  constructor
  · rintro ⟨start,step⟩ r x t
    refine ⟨start x,fun h => ?_⟩
    obtain ⟨rfl,pass⟩ := step x t h
    have turn : allowed ω t.left r → R (.fork (ripple r) (save r t)) := by
      rw [ripple_shift]
      exact pass r
    exact ⟨rfl,fun a => ⟨a,turn a⟩,fun a => ⟨a,turn a⟩⟩
  intro h
  refine ⟨fun x => (h .nil x .nil).1,fun x t a => ⟨?_,?_⟩⟩
  · exact congrArg (fun z : Tree => z.right.left) (((h .nil x t).2 a).1)
  intro r ok
  rw [← ripple_shift]
  exact (((h r x t).2 a).2.2 ok).2

def restrictCode (p R : Predicate) (z : Tree) :=
  z.left = z.right.left ∧ (Stable p R → R z)

theorem stable_restrict (p R : Predicate) : Stable p (restrictCode p R) := by
  refine ⟨fun x => ⟨rfl,fun h => h.1 x⟩,?_⟩
  exact fun x t h => ⟨h.1,fun r ok => ⟨rfl,fun u => (u.2 x t (h.2 u)).2 r ok⟩⟩

theorem restrict_fixed (h : Stable p R) : restrictCode p R = R := by
  funext z
  apply propext
  refine ⟨fun a => a.2 h,fun a => ⟨?_,fun _ => a⟩⟩
  cases z with
  | nil => rfl
  | fork x t => exact (h.2 x t a).1

theorem shift_graph : Graph shift := by
  have x := Graph.input.left.left.left
  have q := Graph.input.left.right.right
  exact Graph.input.fold (.constant highBit)
    ((x.select .nil (.constant highBit)).pair (q.left.pair q.right))

theorem stable_level (a : Level v C) :
    Level v (fun z y => Stable z (catalogued C z y.left)) := by
  have x := Routed.input.left
  have c := Routed.input.right.left
  have init := a.pull (c.pair (x.pair (x.pair .nil)))
  have now := a.pull (Routed.input.right.right.left.pair (c.pair x))
  have same : Level v (fun _ y => y.right.left = y.left.left) := Slice.eq c x.left
  have ok := (Level.id v).pull (Routed.input.right.right.left.pair x)
  have val := Graph.fst.thenDo shift_graph
  have next := a.through
    (Graph.input.right.right.right.left.pair (val.pair (val.pair Graph.input.right.left)))
  exact init.all.and (now.imp (same.and (ok.imp next).all)).all.all

def directory (u : List Nat) (p : Predicate) (y : Tree) :=
  restrictCode p (catalogued (questions u) p y.left) y.right

theorem directory_level (lt : lowerWord u v) : Level v (directory u) := by
  have a := question_level lt
  exact (Slice.eq Routed.input.right.left Routed.input.right.right.left).and
    ((stable_level a).imp (a.pull (Routed.input.left.pair Routed.input.right)))

theorem directory_valid (u : List Nat) : ValidFamily (directory u) :=
  fun ω c => (stable_iff ω _).mp
    (stable_restrict (ω 0) (catalogued (questions u) (ω 0) c))

theorem directory_exact (a : Level u F) :
    ∃ c, ∀ ω, ServiceCoupling ω (F (ω 0)) → catalogued (directory u) (ω 0) c = F (ω 0) := by
  obtain ⟨c,h⟩ := a
  refine ⟨c,fun ω ok => ?_⟩
  have e : catalogued (questions u) (ω 0) c = F (ω 0) :=
    funext fun _ => propext (h _ _)
  change restrictCode (ω 0) (catalogued (questions u) (ω 0) c) = _
  rw [e,restrict_fixed ((stable_iff ..).mpr ok)]

theorem directory_rank (u v : List Nat) (p : Predicate) :
    (∃ C, Level v C ∧ ValidFamily C ∧ Serves u C p) ↔ lowerWord u v := by
  constructor
  · rintro ⟨C,a,_,ok⟩
    have no : ¬Incl v u := by
      intro inc
      obtain ⟨F,b,h,fail⟩ := catalogue_miss (inc _ a)
      obtain ⟨c,s⟩ := ok F b h
      exact fail p c (s _ _)
    exact (strict_iff ..).mpr ⟨(level_cases u v).resolve_right no,no⟩
  intro lt
  refine ⟨_,directory_level lt,directory_valid _,?_⟩
  intro F a ok
  obtain ⟨c,e⟩ := directory_exact a
  refine ⟨c,fun x t => ?_⟩
  have eq : catalogued (directory u) p c = F p := e (fun _ => p) (ok _)
  rw [eq]

end OathKernel
