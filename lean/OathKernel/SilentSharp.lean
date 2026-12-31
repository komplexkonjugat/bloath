import OathKernel.Silent

/- With room for just two visible offers, being able to return both
   labels determines one continuation per label, up to trailing silence.
   One more offer suffices for a genuine choice. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {X : Type} {S : System X Bool Unit} {x y u v : X} {b : Bool} {n : Nat}

def OneSilent (S : System X Bool Unit) :=
  ∀ x y z, S.turn x none y → S.turn y none z → False

def TwoSilent (S : System X Bool Unit) :=
  ∀ x y z t, S.turn x none y → S.turn y none z → S.turn z none t → False

theorem TwoSilent.stops (p : TwoSilent S) : WellFounded (SilentOrder S) :=
  ⟨fun x => .intro x fun y a => .intro y fun z h => .intro z fun t q => (p x y z t a h q).elim⟩

def TraceTotal (S : System X Bool Unit) (x : X) :=
  ∀ w, ∃ y n, Path S x n w y

def FirstEvent (S : System X Bool Unit) (x : X) (b : Bool) (y : X) :=
  ∃ u, Internal S x u ∧ S.turn u (some b) y

theorem FirstEvent.emits (p : FirstEvent S x b y) : EmitsOne S x b y := by
  obtain ⟨u,h,t⟩ := p
  exact emits_split.mpr ⟨_,_,h,t,0,.nil⟩

theorem path_head {w : List Bool} (p : Path S x n (b :: w) y) :
    ∃ z l, FirstEvent S x b z ∧ Path S z l w y := by
  generalize e : b :: w = t at p
  induction p with
  | nil => contradiction
  | @cons _ _ _ a _ tail r p ih =>
    cases a with
    | none =>
      obtain ⟨z,l,⟨u,⟨_,q⟩,s⟩,m⟩ := ih e
      exact ⟨z,l,⟨u,⟨_,.cons r q⟩,s⟩,m⟩
    | some a =>
      change b :: w = a :: tail at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨_,_,⟨_,⟨0,.nil⟩,r⟩,p⟩

theorem OneSilent.short (s : OneSilent S) (p : Internal S x y) :
    y = x ∨ S.turn x none y := by
  rcases internal_step.mp p with e|⟨z,h,t⟩
  · exact .inl e
  rcases internal_step.mp t with rfl|⟨_,q,_⟩
  · exact .inr h
  exact (s _ _ _ h q).elim

theorem OneSilent.exclusive (s : OneSilent S) (d : BinaryTurns S)
    (other : FirstEvent S x (!b) v) (p : S.turn x (some b) y)
    (h : S.turn x none u) {z : X} (q : S.turn u (some b) z) : False := by
  obtain ⟨_,e,t⟩ := other
  have f : b = !b := by
    rcases s.short e with rfl|r
    · exact d.2 _ _ _ _ _ p t
    cases d.1 _ _ _ _ h r
    exact d.2 _ _ _ _ _ q t
  cases b <;> contradiction

theorem OneSilent.unique (s : OneSilent S) (d : BinaryTurns S)
    (other : FirstEvent S x (!b) v) (p : FirstEvent S x b y) (q : FirstEvent S x b u) :
    y = u := by
  obtain ⟨a,i,t⟩ := p
  obtain ⟨c,j,r⟩ := q
  rcases s.short i with rfl|h <;> rcases s.short j with rfl|l
  · exact d.1 _ _ _ _ t r
  · exact (s.exclusive d other t l r).elim
  · exact (s.exclusive d other r h t).elim
  cases d.1 _ _ _ _ h l
  exact d.1 _ _ _ _ t r

theorem TraceTotal.first (h : TraceTotal S x) (b : Bool) : ∃ y, FirstEvent S x b y := by
  obtain ⟨_,_,p⟩ := h [b]
  obtain ⟨_,_,a,_⟩ := path_head p
  exact ⟨_,a⟩

theorem OneSilent.complete (s : OneSilent S) (d : BinaryTurns S) (done : ∀ x, S.done x ())
    (t : TraceTotal S x) : Answers S x := by
  refine answers_by (P := TraceTotal S) done ?_ t
  intro y h b
  obtain ⟨_,a⟩ := h.first (!b)
  obtain ⟨z,q⟩ := h.first b
  obtain ⟨n,f⟩ := q.emits
  refine ⟨z,n,f,fun w => ?_⟩
  obtain ⟨u,_,p⟩ := h (b::w)
  obtain ⟨v,l,r,k⟩ := path_head p
  exact ⟨u,l,s.unique d a r q ▸ k⟩

theorem Tried.trace (done : ∀ x, S.done x ()) (w : List Bool) (t : Tried S w.length x) :
    ∃ y n, Path S x n w y := by
  induction w generalizing x with
  | nil => exact ⟨_,_,.nil⟩
  | cons b w ih =>
    obtain ⟨y,_,p,q⟩ := (tried_step (done x)).mp t b
    obtain ⟨_,_,r⟩ := ih q
    exact ⟨_,_,p.join r⟩

theorem broadcast_returns (w : List Bool) : Returns broadcast () w () := by
  induction w with
  | nil => exact ⟨_,_,.nil,True.intro⟩
  | cons b w ih =>
    obtain ⟨_,_,p,h⟩ := ih
    exact ⟨_,_,.cons (e := some b) ⟨b,rfl⟩ p,h⟩

theorem one_silent (s : OneSilent S) (d : BinaryTurns S) (done : ∀ x, S.done x ()) :
    (Answers S x ↔ TraceTotal S x) ∧ (Answers S x ↔ Behavior S broadcast Eq x ()) ∧
      (Answers S x ↔ FinitePass S broadcast Eq 1 x ()) := by
  have traces (h : FinitePass S broadcast Eq 1 x ()) : TraceTotal S x :=
    fun w => Tried.trace done w (h _)
  refine ⟨⟨fun p => traces (Pass.finite p),s.complete d done⟩,
    ⟨Pass.behavior,fun p => s.complete d done ?_⟩,⟨Pass.finite,fun p => s.complete d done (traces p)⟩⟩
  intro w
  obtain ⟨_,⟨_,_,q,_⟩,_⟩ := p.returns _ _ (broadcast_returns w)
  exact ⟨_,_,q⟩

/- No enumeration of successors, even locally. Split into the immediate
   and delayed answers. If the second test persists, follow its unique
   silent step and repeat by accessibility. -/
theorem Tried.before (done : ∀ x, S.done x ()) (p : Internal S x y) (q : Tried S n y) :
    Tried S n x := by
  cases n with
  | zero => exact True.intro
  | succ n =>
    apply (tried_step (done x)).mpr
    intro b
    obtain ⟨_,h⟩ := p
    obtain ⟨_,_,a,t⟩ := (tried_step (done y)).mp q b
    exact ⟨_,_,h.join a,t⟩

def ExtendsAt (S : System X Bool Unit) (x : X) (b : Bool) (n : Nat) :=
  ∃ y, FirstEvent S x b y ∧ Tried S n y

theorem persist_accessible (cd : CountableCD) (d : BinaryTurns S)
    (a : Acc (SilentOrder S) x) (h : ∀ n, ExtendsAt S x b n) :
    ∃ y, FirstEvent S x b y ∧ ∀ n, Tried S n y := by
  induction a with
  | intro z _ ih =>
    let p : Tests := fun n => ∃ y, S.turn z (some b) y ∧ Tried S n y
    let q : Tests := fun n => ∃ y, S.turn z none y ∧ ExtendsAt S y b n
    have all (n : Nat) : p n ∨ q n := by
      obtain ⟨y,⟨u,t,r⟩,e⟩ := h n
      rcases internal_step.mp t with rfl|⟨v,m,f⟩
      · exact .inl ⟨_,r,e⟩
      exact .inr ⟨_,m,y,⟨_,f,r⟩,e⟩
    have hp : Falls p := by
      rintro _ _ le ⟨_,t,f⟩
      exact ⟨_,t,Horizon.shorten le f⟩
    have hq : Falls q := by
      rintro _ _ le ⟨_,t,_,e,f⟩
      exact ⟨_,t,_,e,Horizon.shorten le f⟩
    rcases constant_domain.mpr cd p q True.intro True.intro hp hq all with k|k
    · obtain ⟨y,t,_⟩ := k 0
      refine ⟨y,⟨_,⟨_,.nil⟩,t⟩,fun n => ?_⟩
      obtain ⟨_,r,e⟩ := k n
      exact d.1 _ _ _ _ r t ▸ e
    obtain ⟨y,t,_⟩ := k 0
    have delayed (n : Nat) : ExtendsAt S y b n := by
      obtain ⟨_,r,e⟩ := k n
      exact d.1 _ _ _ _ r t ▸ e
    obtain ⟨u,⟨l,⟨_,m⟩,v⟩,e⟩ := ih y t delayed
    exact ⟨u,⟨l,⟨_,.cons t m⟩,v⟩,e⟩

theorem accessible_silent (cd : CountableCD) (d : BinaryTurns S) (done : ∀ x, S.done x ())
    (stop : WellFounded (SilentOrder S)) (u : FinitePass S broadcast Eq 1 x ()) :
    Answers S x := by
  refine answers_by (P := fun y => ∀ n, Tried S n y) done ?_ u
  intro y h b
  have f (n : Nat) : ExtendsAt S y b n := by
    obtain ⟨_,_,p,t⟩ := (tried_step (done y)).mp (h (n+1)) b
    obtain ⟨_,_,a,r⟩ := path_head p
    exact ⟨_,a,Tried.before done ⟨_,r⟩ t⟩
  obtain ⟨_,a,t⟩ := persist_accessible cd d (stop.apply _) f
  obtain ⟨_,p⟩ := a.emits
  exact ⟨_,_,p,t⟩

end OathKernel
