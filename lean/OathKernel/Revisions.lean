import OathKernel.Faces

/- A learner may propose an entire finite family of history-dependent
   strategies at once. The lower bound charges only changes to the
   finitely many bits read from them. The upper bound charges changes to
   the entire family, including answers on histories never played. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Learner (w : Nat) := Signals → Nat → Fin w → ReplyTree
def InputRows (m : Nat) (f : Signals) :=
  OpenRows f ∧ ∀ i, m ≤ i → ∀ b n, f i b n = true
def Seen (f g : Signals) (n : Nat) :=
  ∀ i b j, j ≤ n → f i b j = g i b j
def extractBits (m : Nat) {w : Nat} (G : Fin w → ReplyTree) : Matrix w m :=
  fun a i => chosen (G a) i.val

variable {m w k n d : Nat} {f g : Signals} {L : Learner w}
    {p q : Face m} {M : Matrix w m} {A B : Type}

def FiniteUse (m : Nat) (L : Learner w) :=
  ∀ f, InputRows m f → ∀ t, ∃ d, ∀ g, InputRows m g → Seen f g d →
    extractBits m (L f t) = extractBits m (L g t)

def Causal (L : Learner w) := ∀ f g t, Seen f g t → L f t = L g t

theorem Causal.finiteUse (m : Nat) (h : Causal L) : FiniteUse m L :=
  fun _ _ t => ⟨t,fun _ _ e => congrArg (extractBits m) (h _ _ _ e)⟩

def Budget (F : Nat → A) : Nat → Nat → Prop
  | 0, _ => False
  | k+1, t => ∀ i j, t ≤ i → i ≤ j → F i ≠ F j → Budget F k j

theorem Budget.map {F : Nat → A} (u : A → B) (h : Budget F k n) :
    Budget (fun j => u (F j)) k n := by
  induction k generalizing n with
  | zero => exact h.elim
  | succ k ih => exact fun i j l a e => ih (h i j l a (fun t => e (congrArg u t)))

def Settles (L : Learner w) (f : Signals) :=
  ∃ t i, CorrectTree f (L f t i) ∧ ∀ j, t ≤ j → L f j = L f t

def Learns (m w k : Nat) := ∃ L : Learner w, FiniteUse m L ∧ ∀ f, InputRows m f →
  Budget (fun t => extractBits m (L f t)) k 0 ∧ ¬¬Settles L f

def Online (m w k : Nat) := ∃ L : Learner w, Causal L ∧ ∀ f, InputRows m f →
  Budget (L f) k 0 ∧ ¬¬Settles L f

theorem Online.learns (h : Online m w k) : Learns m w k := by
  obtain ⟨L,a,t⟩ := h
  exact ⟨L,a.finiteUse _,fun f e => ⟨(t f e).1.map _,(t f e).2⟩⟩

def onWord (u : Word m) (i : Nat) :=
  if h : i < m then u ⟨i,h⟩ else false

theorem onWord_read (u : Word m) (i : Fin m) : onWord u i.val = u i := by
  rw [onWord,dite_eq_left i.isLt]

def permit (p : Face m) (i : Nat) (b : Bool) :=
  if h : i < m then allowsBit (p ⟨i,h⟩) b else true

theorem permit_read (p : Face m) (i : Fin m) (b : Bool) :
    permit p i.val b = true ↔ ∀ a, p i = some a → b = a := by
  rw [permit,dite_eq_left i.isLt,allows_iff]

def restrictLater (f : Signals) (n : Nat) (p : Face m) : Signals :=
  fun i b t => if t ≤ n then f i b t else permit p i b

structure Fixed (p : Face m) (f : Signals) : Prop where
  outside : ∀ i, m ≤ i → ∀ b n, f i b n = true
  extend : ∀ u, Matches p u → Selects f (onWord u)
  read : ∀ v, Selects f v → Matches p (fun i => v i.val)

def unrestricted : Signals := fun _ _ _ => true

theorem Fixed.initial (m : Nat) : Fixed (blank m) unrestricted :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ e => by contradiction⟩

theorem Fixed.input (h : Fixed p f) : InputRows m f :=
  ⟨fun i _ => ⟨_,fun j _ => h.extend _ (fill_matches p false) i j⟩,h.outside⟩

theorem Fixed.next (h : Fixed p f) (e : Narrows p q) (n : Nat) :
    Fixed q (restrictLater f n q) := by
  constructor
  · intro i l b t
    rw [restrictLater,h.outside i l,permit,dite_eq_right (Nat.not_lt.mpr l)]
    exact ite_self ..
  · intro u a i t
    rw [restrictLater,h.extend u (a.undo e) i t]
    by_cases small : i < m
    · have r := (permit_read q ⟨i,small⟩ (onWord u i)).mpr (by
        rw [show onWord u i = u ⟨i,small⟩ from onWord_read u ⟨i,small⟩]
        exact a _)
      rw [r]
      exact ite_self ..
    rw [permit,dite_eq_right small]
    exact ite_self ..
  intro v t i
  apply (permit_read q i (v i.val)).mp
  have j := t i.val (n+1)
  rwa [restrictLater,ite_eq_right (Nat.not_succ_le_self n)] at j

theorem Fixed.hit (h : Fixed p f) {G : Fin w → ReplyTree} {a : Fin w}
    (t : CorrectTree f (G a)) : Hit p (extractBits m G) := ⟨a,h.read _ t.selects⟩

theorem seen_later (f : Signals) (p : Face m) {i j : Nat} (e : i ≤ j) :
    Seen f (restrictLater f j p) i :=
  fun _ _ _ l => (ite_eq_left (Nat.le_trans l e)).symm

theorem Seen.trans {h : Signals} (r : Seen f g n) (s : Seen g h d) (e : n ≤ d) : Seen f h n :=
  fun _ _ _ l => (r _ _ _ l).trans (s _ _ _ (Nat.le_trans l e))

/- At a face p the environment can leave every unspecified bit open
   forever. A finite observation forces the current matrix; after this
   observation it is still possible to continue with any subface q. -/
theorem revision_lower (fin : FiniteUse m L)
    (success : ∀ f, InputRows m f → ¬¬Settles L f)
    (fixed : Fixed p f) (t d : Nat)
    (cost : ∀ g, InputRows m g → Seen f g d → ∀ j, t ≤ j →
      Hit p (extractBits m (L g j)) → Budget (fun a => extractBits m (L g a)) k j) :
    Enough w k p := by
  induction k generalizing f p t d with
  | zero =>
    apply False.elim
    apply success f fixed.input
    rintro ⟨n,i,yes,steady⟩
    have a := steady (max n t) (Nat.le_max_left ..)
    exact cost f fixed.input (fun _ _ _ _ => rfl) _ (Nat.le_max_right ..)
      (by rw [a]; exact fixed.hit yes)
  | succ k ih =>
    rw [← enough_bit]
    apply Decidable.not_not.mp
    intro no
    apply success f fixed.input
    rintro ⟨n,i,yes,steady⟩
    let b := max n t
    let M := extractBits m (L f b)
    have u : Hit p M := by
      unfold M
      rw [steady b (Nat.le_max_left ..)]
      exact fixed.hit yes
    obtain ⟨j,e⟩ := fin f fixed.input b
    let r := max d j
    apply no
    apply (enough_bit ..).mpr
    refine ⟨M,u,fun q narrow miss => ?_⟩
    refine ih (fixed.next narrow r) b r ?_
    intro g a seen z le good
    have qd := (seen_later f q (Nat.le_max_left d j)).trans seen (Nat.le_max_left ..)
    have qj := (seen_later f q (Nat.le_max_right d j)).trans seen (Nat.le_max_right ..)
    have eq : M = extractBits m (L g b) := e g a qj
    have next := cost g a qd b (Nat.le_max_right ..) (eq ▸ u)
    exact next b z (Nat.le_refl _) le (fun same => miss ((eq.trans same).symm ▸ good))

theorem Learns.enough (h : Learns m w k) : Enough w k (blank m) := by
  obtain ⟨L,fin,pass⟩ := h
  refine revision_lower fin (fun f e => (pass f e).2) (Fixed.initial m) 0 0 ?_
  intro f a _ j _ _
  have b := (pass f a).1
  cases k
  · exact b.elim
  exact fun i l _ => b i l (Nat.zero_le _)

end OathKernel
