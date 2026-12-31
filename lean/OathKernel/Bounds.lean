import OathKernel.Selection

/- A list of weak replies is computable given a depth function. The
   accessibility induction below only produces pointwise existence. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def Rising {I : Type} (a : I → Nat → Bool) :=
  ∀ i n m, n ≤ m → a i n = true → a i m = true

def Bounds (I : Type) :=
  ∀ a : I → Nat → Bool, Rising a → (∀ i, ∃ n, a i n = true) →
    ∃ b : I → Nat, ∀ i, a i (b i) = true

variable {X : Type} {S : System X Bool Unit} {x y : X} {n m : Nat}
  {f : X → Option Bool → List X}

def DepthOK (S : System X Bool Unit) : Nat → X → Prop
  | 0, x => ∀ y, S.turn x none y → False
  | n+1, x => ∀ y, S.turn x none y → DepthOK S n y

def DepthFunction (S : System X Bool Unit) := ∃ b : X → Nat, ∀ x, DepthOK S (b x) x

theorem DepthOK.more (h : DepthOK S n x) (le : n ≤ m) : DepthOK S m x := by
  induction n generalizing x m with
  | zero =>
    cases m with
    | zero => exact h
    | succ => exact fun y a => (h y a).elim
  | succ n ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ m => exact fun y a => ih (h y a) (Nat.le_of_succ_le_succ le)

theorem TwoSilent.depth (h : TwoSilent S) : DepthFunction S :=
  ⟨fun _ => 2,fun x y p z q t r => h x y z t p q r⟩

def near (f : X → Option Bool → List X) : Nat → X → List X
  | 0,x => [x]
  | n+1,x => x :: (f x none).flatMap (near f n)

theorem near_exact (r : ListsTurns S f) (h : DepthOK S n x) :
    y ∈ near f n x ↔ Internal S x y := by
  induction n generalizing x with
  | zero =>
    rw [internal_step,near,List.mem_singleton]
    refine ⟨Or.inl,?_⟩
    rintro (e|⟨z,a,_⟩)
    · exact e
    exact (h z a).elim
  | succ n ih =>
    rw [internal_step,near,List.mem_cons,List.mem_flatMap]
    apply or_congr_right
    constructor
    · rintro ⟨z,t,m⟩
      have a := (r ..).mp t
      exact ⟨_,a,(ih (h _ a)).mp m⟩
    rintro ⟨z,a,v⟩
    exact ⟨_,(r ..).mpr a,(ih (h _ a)).mpr v⟩

theorem weak_lists (r : ListsTurns S f) (h : DepthFunction S) :
    ∃ g : X → Bool → List X, ∀ x b y, y ∈ g x b ↔ EmitsOne S x b y := by
  obtain ⟨bound,s⟩ := h
  let q := fun x => near f (bound x) x
  have e (x y) : y ∈ q x ↔ Internal S x y := near_exact r (s x)
  refine ⟨fun x b => (q x).flatMap (fun u => (f u (some b)).flatMap q),?_⟩
  intro x b y
  unfold ListsTurns at r
  simp only [List.mem_flatMap,r,e,emits_split]
  exact ⟨fun ⟨u,a,v,t,g⟩ => ⟨u,v,a,t,g⟩,fun ⟨u,v,a,t,g⟩ => ⟨u,a,v,t,g⟩⟩

theorem common_depth (xs : List X) (h : ∀ z ∈ xs, ∃ n, DepthOK S n z) :
    ∃ n, ∀ z ∈ xs, DepthOK S n z := by
  induction xs with
  | nil => exact ⟨0,fun _ e => by contradiction⟩
  | cons x xs ih =>
    obtain ⟨n,t⟩ := h x List.mem_cons_self
    obtain ⟨m,u⟩ := ih (fun z e => h z (.tail _ e))
    refine ⟨max n m,fun z e => ?_⟩
    rcases List.mem_cons.mp e with rfl|a
    · exact t.more (Nat.le_max_left ..)
    exact (u _ a).more (Nat.le_max_right ..)

theorem pointwise_depth (r : ListsTurns S f) (a : Acc (SilentOrder S) x) :
    ∃ n, DepthOK S n x := by
  induction a with
  | intro z _ ih =>
    obtain ⟨n,b⟩ := common_depth (f z none) (fun u t => ih _ ((r ..).mp t))
    exact ⟨n+1,fun u t => b _ ((r ..).mpr t)⟩

def depthTest (f : X → Option Bool → List X) : Nat → X → Bool
  | 0,x => (f x none).all (fun _ => false)
  | n+1,x => (f x none).all (depthTest f n)

theorem depthTest_exact (r : ListsTurns S f) (n : Nat) (x : X) :
    depthTest f n x = true ↔ DepthOK S n x := by
  unfold ListsTurns at r
  induction n generalizing x with
  | zero => simp only [depthTest,List.all_eq_true,r,Bool.false_eq_true,DepthOK]
  | succ n ih => simp only [depthTest,List.all_eq_true,r,ih,DepthOK]

theorem Bounds.depth (p : Bounds Nat) (e : Indexing X) (r : ListsTurns S f)
    (a : AccessibleSilent S) : DepthFunction S := by
  have h := depthTest_exact r
  let t := fun i n => depthTest f n (e.get i)
  have rising : Rising t := fun _ _ _ l q => (h ..).mpr (((h ..).mp q).more l)
  have eventually (i) : ∃ n, t i n = true := by
    obtain ⟨n,q⟩ := pointwise_depth r (a.apply (e.get i))
    exact ⟨n,(h ..).mpr q⟩
  obtain ⟨b,v⟩ := p t rising eventually
  refine ⟨fun x => b (e.put x),fun x => ?_⟩
  have d := (h _ (e.get (e.put x))).mp (v (e.put x))
  rwa [e.ok] at d

def BoundedUniformReplies :=
  ∀ {X : Type}, Indexing X → ∀ S : System X Bool Unit, (∀ x, S.done x ()) →
    Listed S → DepthFunction S → ∃ go, Resolves S go

def AccessibleHistory :=
  ∀ {X : Type}, Indexing X → ∀ (S : System X Bool Unit) (x : X),
    Listed S → AccessibleSilent S → AllObservations S x → Responds S x

theorem WKL.bounded (w : WKL) : BoundedUniformReplies := by
  rintro X e S done ⟨f,r⟩ h
  obtain ⟨g,m⟩ := weak_lists r h
  exact w.resolves e done m

theorem BoundedUniformReplies.single (p : BoundedUniformReplies) : SingleReplies := by
  intro X e S x l a h
  obtain ⟨go,r⟩ := p e S h.done l a.depth
  exact r.responds h.finite

theorem single_iff_wkl : SingleReplies ↔ WKL :=
  ⟨fun h => h.parallel.wkl,fun h => BoundedUniformReplies.single h.bounded⟩

theorem bounded_iff_wkl : BoundedUniformReplies ↔ WKL :=
  ⟨fun h => single_iff_wkl.mp h.single,WKL.bounded⟩

theorem WKL.uniform (w : WKL) (p : Bounds Nat) : UniformReplies := by
  rintro X e S done ⟨f,r⟩ h
  exact w.bounded e S done ⟨f,r⟩ (p.depth e r h)

theorem UniformReplies.history (p : UniformReplies) : AccessibleHistory := by
  intro X e S x l a h
  obtain ⟨go,r⟩ := p e S h.done l a
  exact r.responds h.finite

theorem AccessibleHistory.single (p : AccessibleHistory) : SingleReplies :=
  fun e S x l a h => p e S x l a.stops h

def DAC (I Y : Type) : Prop :=
  ∀ r : I → Y → Bool, (∀ i, ∃ y, r i y = true) →
    ∃ f : I → Y, ∀ i, r i (f i) = true

def pickThrough (r : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cond (r (n+1)) (n+1) (pickThrough r n)

theorem Bounds.iff_dac {I : Type} : Bounds I ↔ DAC I Nat := by
  constructor
  · intro p r h
    let a (i : I) (n : Nat) := r i (pickThrough (r i) n)
    have rising : Rising a := by
      intro i n m le hit
      induction le with
      | refl => exact hit
      | @step j _ ih =>
        change r i (cond (r i j.succ) j.succ (pickThrough (r i) j)) = true
        cases e : r i j.succ with
        | false => exact ih
        | true => exact e
    have eventually (i : I) : ∃ n, a i n = true := by
      obtain ⟨n,t⟩ := h i
      refine ⟨n,?_⟩
      cases n with
      | zero => exact t
      | succ j =>
        change r i (cond (r i j.succ) j.succ (pickThrough (r i) j)) = true
        rw [t]
        exact t
    obtain ⟨b,v⟩ := p a rising eventually
    exact ⟨fun i => pickThrough (r i) (b i),v⟩
  exact fun p a _ h => p a h

theorem bounds_iff_dac : Bounds Nat ↔ DAC Nat Nat := Bounds.iff_dac

def ChoiceFor (C : (Nat → Nat → Prop) → Prop) : Prop :=
  ∀ R : Nat → Nat → Prop, C R → (∀ i, ∃ j, R i j) →
    ∃ f : Nat → Nat, ∀ i, R i (f i)

def Sigma01 (R : Nat → Nat → Prop) : Prop :=
  ∃ r : Nat → Nat → Nat → Bool, ∀ i j, R i j ↔ ∃ k, r i j k = true

def Delta01 (R : Nat → Nat → Prop) : Prop :=
  Sigma01 R ∧
    ∃ s : Nat → Nat → Nat → Bool, ∀ i j, R i j ↔ ∀ k, s i j k = true

theorem bool_delta01 (r : Nat → Nat → Bool) : Delta01 (fun i j => r i j = true) :=
  ⟨⟨fun i j _ => r i j,fun _ _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩,
   ⟨fun i j _ => r i j,fun _ _ => ⟨fun h _ => h,fun h => h 0⟩⟩⟩

theorem dac_iff_sigma01 : DAC Nat Nat ↔ ChoiceFor Sigma01 := by
  constructor
  · rintro p R ⟨r,e⟩ h
    let t (i n : Nat) := r i (diagPair n).1 (diagPair n).2
    have total (i : Nat) : ∃ n, t i n = true := by
      obtain ⟨j,u⟩ := h i
      obtain ⟨k,v⟩ := (e i j).mp u
      refine ⟨pairIndex j k,?_⟩
      change r i (diagPair (pairIndex j k)).1 (diagPair (pairIndex j k)).2 = true
      rw [pair_inverse]
      exact v
    obtain ⟨f,w⟩ := p t total
    exact ⟨fun i => (diagPair (f i)).1,fun i =>
      (e i _).mpr ⟨(diagPair (f i)).2,w i⟩⟩
  exact fun p r => p (fun i j => r i j = true) (bool_delta01 r).1

theorem dac_iff_delta01 : DAC Nat Nat ↔ ChoiceFor Delta01 :=
  ⟨fun p R d => dac_iff_sigma01.mp p R d.1,
   fun p r => p (fun i j => r i j = true) (bool_delta01 r)⟩

end OathKernel
