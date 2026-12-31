import OathKernel.Parallel

/- A resolver chooses a next state. For a single starting state one
   can ask for less: states indexed by the history of the opponent's
   questions. Neither demand is part of the definition of simulation. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {X : Type} {S : System X Bool Unit} {x y : X} {go : X → Bool → X}

def Lasts (S : System X Bool Unit) (x : X) := ∀ n, Tried S n x
def Resolves (S : System X Bool Unit) (go : X → Bool → X) :=
  ∀ x, Lasts S x → ∀ b, EmitsOne S x b (go x b) ∧ Lasts S (go x b)

def Responds (S : System X Bool Unit) (x : X) :=
  ∃ g : List Bool → X, g [] = x ∧ ∀ w b, EmitsOne S (g w) b (g (b::w))

def responses (go : X → Bool → X) (x : X) : List Bool → X
  | [] => x
  | b::w => go (responses go x w) b

theorem Resolves.responds (r : Resolves S go) (h : Lasts S x) : Responds S x := by
  refine ⟨responses go x,rfl,fun w b => ?_⟩
  have p : Lasts S (responses go x w) := by
    induction w with
    | nil => exact h
    | cons a _ ih => exact (r _ ih a).2
  exact (r _ p b).1

theorem Responds.simulates (d : ∀ x, S.done x ()) (p : Responds S x) : Answers S x := by
  obtain ⟨g,rfl,q⟩ := p
  refine answers_by (P := fun y => ∃ w, y = g w) d ?_ ⟨[],rfl⟩
  rintro _ ⟨w,rfl⟩ b
  obtain ⟨_,m⟩ := q w b
  exact ⟨_,_,m,_,rfl⟩

theorem Responds.runs (p : Responds S x) (a : Nat → Bool) :
    ∃ z : Nat → X, z 0 = x ∧ ∀ i, EmitsOne S (z i) (a i) (z (i+1)) := by
  obtain ⟨g,e,q⟩ := p
  exact ⟨fun i => g (bitsBefore a i),e,fun i => q _ _⟩

/- When no two silent steps are adjacent, select the head of the
   list of immediate post-event states. A trailing silent move could
   lose the right to make the next reply and must be omitted. -/
theorem OneSilent.resolves (s : OneSilent S) (d : BinaryTurns S) (done : ∀ x, S.done x ())
    (l : Listed S) : ∃ go, Resolves S go := by
  obtain ⟨f,t⟩ := l
  let g := fun x => x :: f x none
  have m (x y : X) : y ∈ g x ↔ Internal S x y := by
    rw [internal_step]
    simp only [g,List.mem_cons,t x none y]
    constructor
    · rintro (p|h)
      · exact .inl p
      exact .inr ⟨_,h,0,.nil⟩
    rintro (p|⟨z,h,j⟩)
    · exact .inl p
    rcases internal_step.mp j with rfl|⟨_,v,_⟩
    · exact .inr h
    exact False.elim (s _ _ _ h v)
  let next := fun x b => (g x).flatMap (fun y => f y (some b))
  have eq (x b y) : y ∈ next x b ↔ FirstEvent S x b y := by
    unfold ListsTurns at t
    simp only [next,List.mem_flatMap,m,t,FirstEvent]
  refine ⟨fun x b => (next x b).headD x,?_⟩
  intro x h b
  have tr : TraceTotal S x := fun w => Tried.trace done w (h _)
  obtain ⟨u,v⟩ := tr.first (!b)
  have first : FirstEvent S x b ((next x b).headD x) := by
    obtain ⟨y,e⟩ := tr.first b
    have mem := (eq _ _ _).mpr e
    apply (eq _ _ _).mp
    generalize next x b = l at mem ⊢
    cases l with
    | nil => contradiction
    | cons => exact List.mem_cons_self
  refine ⟨first.emits,Pass.finite (s.complete d done ?_)⟩
  intro w
  obtain ⟨_,_,p⟩ := tr (b::w)
  obtain ⟨y,_,r,q⟩ := path_head p
  exact ⟨_,_,s.unique d v r first ▸ q⟩

/- Maximize a decreasing survival profile on the whole finite list.
   The comparisons can be made in parallel for all pairs of states,
   even at positions where no reply can survive indefinitely. -/
def bestIn (choose : X → X → X) (x : X) : List X → X
  | [] => x
  | y::l => choose x (bestIn choose y l)

def resolveList (choose : X → X → X) (z : X) : List X → X
  | [] => z
  | y::l => bestIn choose y l

theorem bestIn_mem {choose : X → X → X} (h : ∀ a b, choose a b = a ∨ choose a b = b)
    (x : X) (l : List X) : bestIn choose x l ∈ x::l := by
  induction l generalizing x with
  | nil => exact List.mem_cons_self
  | cons y l ih =>
    rw [bestIn,List.mem_cons]
    rcases h x (bestIn choose y l) with q|q
    · exact .inl q
    exact .inr (q.symm ▸ ih y)

theorem bestIn_good {choose : X → X → X} {P : X → Prop}
    (h : ∀ x y, P x ∨ P y → P (choose x y))
    (x : X) (l : List X) (p : ∃ z ∈ x::l, P z) : P (bestIn choose x l) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,m,q⟩ := p
    exact List.mem_singleton.mp m ▸ q
  | cons y l ih =>
    obtain ⟨z,m,q⟩ := p
    apply h
    rcases List.mem_cons.mp m with rfl|a
    · exact .inl q
    exact .inr (ih y ⟨z,a,q⟩)

theorem WKL.resolves (w : WKL) (e : Indexing X) (done : ∀ x, S.done x ())
    {g : X → Bool → List X} (p : ∀ x b y, y ∈ g x b ↔ EmitsOne S x b y) :
    ∃ go, Resolves S go := by
  let u := fun (z : X × X) (b : Bool) => if b then z.1 else z.2
  let f := fun z b n => roundsTest g n (u z b)
  have all := roundsTest_exact done p
  have d : Descending f :=
    fun _ _ _ _ le q => (all ..).mpr (Horizon.shorten le ((all ..).mp q))
  obtain ⟨pick,t⟩ := w.parallel.better (e.prod e) d
  let choose := fun x y => u (x,y) (pick (x,y))
  have either (x y : X) : choose x y = x ∨ choose x y = y := by
    dsimp only [choose]
    cases pick (x,y)
    · exact .inr rfl
    exact .inl rfl
  have wins (n : Nat) (x y : X) (h : Tried S n x ∨ Tried S n y) : Tried S n (choose x y) := by
    apply (all ..).mp
    rcases h with m|m
    · exact t (x,y) n true ((all ..).mpr m)
    exact t (x,y) n false ((all ..).mpr m)
  refine ⟨fun x b => resolveList choose x (g x b),?_⟩
  intro x h b
  have q (n : Nat) : ∃ y ∈ g x b, Tried S n y := by
    obtain ⟨_,_,r,c⟩ := (tried_step (done x)).mp (h (n+1)) b
    exact ⟨_,(p ..).mpr ⟨_,r⟩,c⟩
  refine ⟨(p ..).mp ?_,fun n => ?_⟩ <;> dsimp only
  · have ne := q 0
    generalize g x b = l at ne ⊢
    cases l with
    | nil => obtain ⟨_,m,_⟩ := ne; contradiction
    | cons => exact bestIn_mem either _ _
  have ne := q n
  generalize j : g x b = l at ne ⊢
  cases l with
  | nil => obtain ⟨_,m,_⟩ := ne; contradiction
  | cons => exact bestIn_good (wins n) _ _ ne

def UniformReplies :=
  ∀ {X : Type}, Indexing X → ∀ S : System X Bool Unit, (∀ x, S.done x ()) →
    Listed S → AccessibleSilent S → ∃ go, Resolves S go

def SingleReplies :=
  ∀ {X : Type}, Indexing X → ∀ (S : System X Bool Unit) (x : X),
    Listed S → TwoSilent S → AllObservations S x → Responds S x

theorem UniformReplies.single (p : UniformReplies) : SingleReplies := by
  intro _ e T y l a h
  obtain ⟨_,r⟩ := p e T h.done l a.stops
  exact r.responds h.finite

end OathKernel
