import OathKernel.Collect

/- A signed question requests either evidence for a formula or evidence
   against it. Only the data case of the classifier is used. At an
   implication a positive request may refute the antecedent or establish
   the consequent. This expansion is sound constructively; the converse
   for arbitrary predicates will require excluded middle. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def signTag (b : Bool) := if b then Tree.nil else key 1
def requestAt (b : Bool) (c x : Tree) := triple (signTag b) c x
def polarity (d : Tree) := decide (d.left = .nil)
def oracleCode := Tree.fork (key 1) .nil
def Asserts (b : Bool) (P : Prop) := if b then P else ¬P
def PairRule (all : Bool) (l r a y : Tree) :=
  if all then y = a.select l r else y = l ∨ y = r
def BinderRule (all s : Bool) (c x a y : Tree) :=
  y = requestAt s c (.fork (if all then a else y.right.right.left) x)
def BinaryRule (s : Bool) (op c d x : Tree) : Tree → Predicate :=
  if op = key 0 then PairRule s (requestAt s c x) (requestAt s d x) else
  if op = key 1 then PairRule (!s) (requestAt s c x) (requestAt s d x) else
  if op = key 2 then PairRule (!s) (requestAt (!s) c x) (requestAt s d x) else
  if op = key 3 then BinderRule s s c x else
  if op = key 4 then BinderRule (!s) s c x else
  if op = key 5 then fun _ y => y = requestAt s d (route c x) else fun _ _ => s = false
def TerminalRule (s : Bool) (c x : Tree) :=
  c = oracleCode ∨ Asserts s (c = .fork (key 0) .nil ∧ x.left = x.right)
def expandSigned (s : Bool) (c x : Tree) : Tree → Predicate :=
  if c.right = .nil then fun _ _ => TerminalRule s c x
  else BinaryRule s c.left c.right.left c.right.right x
def expand : Game := fun d =>
  expandSigned (polarity d) d.right.left d.right.right

def BothOrEither (b : Bool) (P Q : Prop) := if b then P ∧ Q else P ∨ Q
def AllOrOne (b : Bool) (P : Predicate) := if b then ∀ a, P a else ∃ a, P a
def Fulfills (P : Predicate) (t : Tree → Predicate) :=
  ∀ a, ∃ y, t a y ∧ P y
def Expands (P : Predicate) := ∀ d, P d → Fulfills P (expand d)
def ReadsCorrectly (P q : Predicate) :=
  ∀ s x, P (requestAt s oracleCode x) → Asserts s (q x)
def judges (q : Predicate) (d : Tree) :=
  Asserts (polarity d) (truth 0 q d.right.left d.right.right)

variable {P q : Predicate} {s : Bool} {c d x y : Tree} {A B : Prop}

theorem polarity_eq (s : Bool) (c x : Tree) : polarity (requestAt s c x) = s := by
  cases s <;> rfl

theorem expand_eq (s : Bool) (c x : Tree) :
    expand (requestAt s c x) = expandSigned s c x := by rw [expand,polarity_eq]; rfl

theorem judges_eq (q : Predicate) (s : Bool) (c x : Tree) :
    judges q (requestAt s c x) = Asserts s (truth 0 q c x) := by rw [judges,polarity_eq]; rfl

theorem pair_rule (P : Predicate) (b : Bool) (l r : Tree) :
    Fulfills P (PairRule b l r) ↔ BothOrEither b (P l) (P r) := by
  cases b with
  | false =>
    constructor
    · intro h
      obtain ⟨_,e,t⟩ := h .nil
      rcases (show _ = l ∨ _ = r from e) with rfl|rfl
      · exact .inl t
      exact .inr t
    intro h _
    rcases (show P l ∨ P r from h) with t|t
    · exact ⟨l,.inl rfl,t⟩
    exact ⟨r,.inr rfl,t⟩
  | true =>
    constructor
    · intro h
      obtain ⟨u,e,t⟩ := h .nil
      obtain ⟨v,f,k⟩ := h (key 1)
      exact ⟨(show u = l from e) ▸ t,(show v = r from f) ▸ k⟩
    intro h a
    cases a
    · exact ⟨l,rfl,h.1⟩
    exact ⟨r,rfl,h.2⟩

theorem binder_rule (P : Predicate) (b s : Bool) (c x : Tree) :
    Fulfills P (BinderRule b s c x) ↔
      AllOrOne b (fun a => P (requestAt s c (.fork a x))) := by
  cases b with
  | false =>
    constructor
    · intro h
      obtain ⟨v,e,t⟩ := h .nil
      exact ⟨v.right.right.left,(congrArg P (show v = requestAt s c
        (.fork v.right.right.left x) from e)).mp t⟩
    rintro ⟨v,t⟩ _
    exact ⟨requestAt s c (.fork v x),rfl,t⟩
  | true =>
    constructor
    · intro h a
      obtain ⟨v,e,t⟩ := h a
      exact (show v = requestAt s c (.fork a x) from e) ▸ t
    exact fun h a => ⟨requestAt s c (.fork a x),rfl,h a⟩

def binaryTruth (op c : Tree) (A B : Predicate) (x : Tree) :=
  if op = key 0 then A x ∧ B x else
  if op = key 1 then A x ∨ B x else
  if op = key 2 then A x → B x else
  if op = key 3 then ∀ y, A (.fork y x) else
  if op = key 4 then ∃ y, A (.fork y x) else
  if op = key 5 then B (route c x) else False

theorem first_order_truth (q : Predicate) (op c d x : Tree) :
    truth 0 q (.fork op (.fork c d)) x =
      binaryTruth op c (truth 0 q c) (truth 0 q d) x := by
  change binaryCase (fun _ _ => False) op c (truth 0 q c) (truth 0 q d) x = _
  unfold binaryTruth
  split
  · subst op; simp [binaryCase,key]
  split
  · subst op; simp [binaryCase,key]
  split
  · subst op; simp [binaryCase,key]
  split
  · subst op; simp [binaryCase,key]
  split
  · subst op; simp [binaryCase,key]
  split
  · subst op; simp [binaryCase,key]
  simp_all [binaryCase]

theorem oracle_truth (q : Predicate) (x : Tree) : truth 0 q oracleCode x = q x := by
  change leafCase q (key 1) x = _
  simp [leafCase,key]

theorem terminal_sound (h : TerminalRule s (.fork c .nil) x)
    (read : Tree.fork c .nil = oracleCode → Asserts s (q x)) :
    Asserts s (truth 0 q (.fork c .nil) x) := by
  by_cases a : c = key 1
  · subst c
    rw [show Tree.fork (key 1) .nil = oracleCode from rfl,oracle_truth]
    exact read rfl
  have e : truth 0 q (.fork c .nil) x = (c = key 0 ∧ x.left = x.right) := by
    change leafCase q c x = _
    simp [leafCase,a]
  rw [e]
  have ok := (show (Tree.fork c .nil = oracleCode) ∨ _ from h).resolve_left
    (fun p => a (Tree.fork.inj p).1)
  simpa only [Tree.fork.injEq,and_true] using ok

theorem sign_unique {t : Bool} (a : Asserts s A) (v : Asserts t A) : s = t := by
  cases s <;> cases t
  · rfl
  · exact (a v).elim
  · exact (v a).elim
  rfl

theorem sound_and {X Y : Prop} (a : X → Asserts s A) (v : Y → Asserts s B)
    (t : BothOrEither s X Y) : Asserts s (A ∧ B) := by
  cases s
  · exact fun h => (show X ∨ Y from t).elim (fun u => a u h.1) (fun u => v u h.2)
  exact ⟨a t.1,v t.2⟩

theorem sound_or {X Y : Prop} (a : X → Asserts s A) (v : Y → Asserts s B)
    (t : BothOrEither (!s) X Y) : Asserts s (A ∨ B) := by
  cases s
  · exact fun h => h.elim (a t.1) (v t.2)
  exact (show X ∨ Y from t).imp a v

theorem sound_imp {X Y : Prop} (a : X → Asserts (!s) A) (v : Y → Asserts s B)
    (t : BothOrEither (!s) X Y) : Asserts s (A → B) := by
  cases s
  · exact fun h => v t.2 (h (a t.1))
  exact fun h => (show X ∨ Y from t).elim (fun u => (a u h).elim) v

theorem sound_all {X A : Predicate} (p : ∀ t, X t → Asserts s (A t))
    (t : AllOrOne s X) : Asserts s (∀ x, A x) := by
  cases s
  · obtain ⟨i,u⟩ := t
    exact fun h => p i u (h i)
  exact fun i => p _ (t i)

theorem sound_ex {X A : Predicate} (p : ∀ t, X t → Asserts s (A t))
    (t : AllOrOne (!s) X) : Asserts s (∃ x, A x) := by
  cases s
  · exact fun ⟨i,a⟩ => p _ (t i) a
  obtain ⟨i,u⟩ := t
  exact ⟨i,p i u⟩

end OathKernel
