import OathKernel.Forcing

/- Put the density operator on top of a signed assertion. It commutes
   with conjunction and universal challenge. At a choice of a disjunct
   or a witness the density operator remains outside the choice. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def Dense {W : Type} {p : Predicate} (K : Worlds W p) (s : Bool) (c x : Tree) (w : W) :=
  Often K w (Supports K s c x)

def equalCode := Tree.fork (key 0) .nil

variable {W : Type} {p : Predicate} {K : Worlds W p} {v w : W} {s : Bool}
  {c d x : Tree} {A B : W → Prop}

theorem Often.of_persistent (P : W → Prop) (h : ∀ u, K.le w u → P u) : Often K w P :=
  fun u e => ⟨u,K.refl _,h _ e⟩

theorem Often.join (h : Often K w (fun v => Often K v A)) : Often K w A :=
  h.comp (fun _ _ => id)

theorem Supports.dense (h : Supports K s c x w) : Dense K s c x w :=
  Often.of_persistent _ (fun _ => h.later)

theorem Dense.later (h : Dense K s c x w) (a : K.le w v) : Dense K s c x v :=
  Often.later h a

theorem dense_front (j : c ≠ oracleCode) : Dense K s c x w ↔
    ∀ a, Often K w (fun v => ∃ y, expandSigned s c x a y ∧ Possible K v y) := by
  constructor
  · intro h a
    exact Often.comp h (fun _ _ g => (supports_eq.mp g).2 a)
  exact fun h => (supports_eq.mpr ⟨fun e => (j e).elim,h⟩).dense

theorem dense_binary (s : Bool) (op c d x : Tree) : Dense K s (.fork op (.fork c d)) x w ↔
    ∀ a, Often K w (fun v => ∃ y, BinaryRule s op c d x a y ∧ Possible K v y) := by
  rw [dense_front (by intro h; cases h),expand_binary]

theorem dense_and : Dense K true (node 0 c d) x w ↔ Dense K true c x w ∧ Dense K true d x w := by
  rw [node,dense_binary]
  constructor
  · intro h
    constructor
    · apply (h .nil).map
      rintro u ⟨y,e,b⟩
      exact (congrArg (Possible K u) (show y = requestAt true c x from e)).mp b
    apply (h (key 1)).map
    rintro u ⟨y,e,b⟩
    exact (congrArg (Possible K u) (show y = requestAt true d x from e)).mp b
  rintro ⟨a,b⟩ (_|⟨_,_⟩)
  · exact Often.map a (fun _ h => ⟨requestAt true c x,rfl,h⟩)
  exact Often.map b (fun _ h => ⟨requestAt true d x,rfl,h⟩)

theorem dense_imp : Dense K true (node 2 c d) x w ↔
    Often K w (fun v => Dense K false c x v ∨ Dense K true d x v) := by
  rw [node,dense_binary]
  constructor
  · intro h
    apply (h .nil).map
    rintro u ⟨y,e,h⟩
    rcases (show y = requestAt false c x ∨ y = requestAt true d x from e) with rfl|rfl
    · exact .inl (Supports.dense h)
    exact .inr (Supports.dense h)
  intro h a
  apply h.comp
  rintro v _ (t|t)
  · exact Often.map t (fun _ b => ⟨_,Or.inl rfl,b⟩)
  exact Often.map t (fun _ b => ⟨_,Or.inr rfl,b⟩)

theorem dense_all : Dense K true (node 3 c .nil) x w ↔
    ∀ a, Dense K true c (.fork a x) w := by
  rw [node,dense_binary]
  constructor
  · intro h a
    apply (h a).map
    rintro u ⟨y,e,b⟩
    exact (congrArg (Possible K u) (show y = requestAt true c (.fork a x) from e)).mp b
  exact fun h a => Often.map (h a) (fun _ t => ⟨requestAt true c (.fork a x),rfl,t⟩)

theorem dense_ex : Dense K true (node 4 c .nil) x w ↔
    Often K w (fun u => ∃ a, Dense K true c (.fork a x) u) := by
  rw [node,dense_binary]
  constructor
  · intro h
    apply (h .nil).map
    rintro u ⟨y,e,b⟩
    have t : y = requestAt true c (.fork y.right.right.left x) := e
    exact ⟨_,Supports.dense ((congrArg (Possible K u) t).mp b)⟩
  intro h a
  apply h.comp
  rintro u _ ⟨z,t⟩
  exact Often.map t (fun _ b => ⟨requestAt true c (.fork z x),rfl,b⟩)

theorem dense_pull : Dense K s (node 5 c d) x w ↔ Dense K s d (route c x) w := by
  rw [node,dense_binary]
  constructor
  · intro h
    apply (h .nil).map
    rintro u ⟨y,e,b⟩
    exact (congrArg (Possible K u) (show y = requestAt s d (route c x) from e)).mp b
  exact fun h _ => Often.map h (fun _ b => ⟨requestAt s d (route c x),rfl,b⟩)

theorem dense_read : Dense K s oracleCode x w ↔ Often K w (Known K s x) := by
  constructor
  · exact fun h => Often.map h (fun _ b => (supports_eq.mp b).1 rfl)
  intro h
  apply h.map
  intro v t
  let d := requestAt s oracleCode x
  refine ⟨fun u y => K.le v u ∧ y = d,v,?_,K.refl _,K.refl _,rfl⟩
  rintro u _ ⟨e,rfl⟩
  constructor
  · intro _
    rw [show d = requestAt s oracleCode x from rfl,polarity_eq]
    exact t.later e
  intro _ z l
  refine ⟨z,K.refl _,d,?_,K.trans e l,rfl⟩
  rw [show d = requestAt s oracleCode x from rfl,expand_eq]
  exact Or.inl rfl

theorem supports_equal (e : Asserts s (x.left = x.right)) : Supports K s equalCode x w := by
  let d := requestAt s equalCode x
  refine ⟨fun _ y => y = d,w,?_,K.refl _,rfl⟩
  rintro u _ rfl
  refine ⟨fun h => by change equalCode = oracleCode at h; contradiction,
    fun a v _ => ⟨v,K.refl _,d,?_,rfl⟩⟩
  rw [show d = requestAt s equalCode x from rfl,expand_eq]
  change TerminalRule s equalCode x
  right
  simpa only [equalCode,eq_self,true_and] using e

theorem dense_equal : Dense K s equalCode x w ↔ Asserts s (x.left = x.right) := by
  constructor
  · intro h
    obtain ⟨_,_,_,a,_⟩ := (dense_front (by intro e; contradiction) |>.mp h .nil).now
    change TerminalRule s equalCode x at a
    rcases a with a|a
    · contradiction
    simpa only [equalCode,eq_self,true_and] using a
  exact fun e => (supports_equal e).dense

theorem dense_supplied : Dense K s oracleCode (.fork (key 1) x) w ↔ Asserts s (p x) := by
  rw [dense_read]
  constructor
  · intro h
    obtain ⟨v,_,k⟩ := h.now
    have a := k v (K.refl _)
    rw [← K.extendsAt v x]
    exact a
  exact fun a => Often.of_persistent _ (fun _ _ v _ => by rw [← K.extendsAt v x] at a; exact a)

end OathKernel
