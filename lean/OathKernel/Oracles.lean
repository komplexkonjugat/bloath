import OathKernel.Satisfaction

/- With the parameter off every read goes to the given provider. With it
   on, reads of (key 1, x) are still fixed, and all other addresses may
   be filled privately. Conflicting readings of an address are forbidden. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def supplied (b : Bool) (x : Tree) := !b || decide (x.left = key 1)
def sourceAt (b : Bool) (x : Tree) := if b then x.right else x

def Respects (b : Bool) (p q : Predicate) :=
  ∀ x, supplied b x = true → (q x ↔ p (sourceAt b x))

def readPair (b : Bool) (p : Predicate) : ConflictTest := fun d e =>
  d.right.left = oracleCode →
    (supplied b d.right.right = true →
      Asserts (polarity d) (p (sourceAt b d.right.right))) ∧
    (e.right.left = oracleCode → d.right.right = e.right.right → polarity d = polarity e)

def signedBoard (b : Bool) : Games := fun p => tasks (readPair b p) expand
def signedWin (b : Bool) (p : Predicate) (s : Bool) (c x : Tree) :=
  Win (signedBoard b p) (singletonTask (requestAt s c x))

variable {b s : Bool} {P p q : Predicate} {c x : Tree}

theorem respects_extends (p q : Predicate) : Respects true p q ↔ Extends p q := by
  constructor
  · intro h x
    exact h (.fork (key 1) x) rfl
  intro h y t
  have a : y.left = key 1 := of_decide_eq_true t
  cases y with
  | nil => contradiction
  | fork z u =>
    change z = key 1 at a
    subst z
    exact h u

theorem respects_same (p : Predicate) : Respects false p p := fun _ _ => .rfl

theorem judges_read {d : Tree} (h : judges q d) (e : d.right.left = oracleCode) :
    Asserts (polarity d) (q d.right.right) := by
  rwa [judges,e,oracle_truth] at h

theorem Respects.joint (u : Respects b p q) (e : Definite q) :
    Joint (readPair b p) expand (judges q) := by
  refine ⟨?_,e.expands⟩
  intro d v h a t
  have r := judges_read h t
  constructor
  · intro j
    rwa [← u _ j]
  intro g same
  have f := judges_read a g
  rw [← same] at f
  exact sign_unique r f

theorem Respects.signed (u : Respects b p q) (e : Definite q)
    (ok : Asserts s (truth 0 q c x)) : signedWin b p s c x := by
  apply Coherent.wins
  exact ⟨_,u.joint e,by rw [judges_eq]; exact ok⟩

def privateInterpretation (b : Bool) (p P : Predicate) : Predicate := fun x =>
  if supplied b x then p (sourceAt b x) else P (requestAt true oracleCode x)

theorem private_respects (b : Bool) (p P : Predicate) :
    Respects b p (privateInterpretation b p P) := by
  intro x t
  rw [privateInterpretation,ite_eq_left t]

theorem Joint.private (h : Joint (readPair b p) expand P) :
    ReadsCorrectly P (privateInterpretation b p P) := by
  intro s x a
  rw [privateInterpretation]
  split
  next t =>
    have v := (h.1 _ _ a a rfl).1 t
    rw [polarity_eq] at v
    exact v
  next =>
    cases s
    · intro u
      have bad := (h.1 _ _ a u rfl).2 rfl rfl
      rw [polarity_eq,polarity_eq] at bad
      contradiction
    exact a

theorem GraphSteps.extension (g : GraphSteps) (h : signedWin true p s c x) :
    ∃ q, Extends p q ∧ Asserts s (truth 0 q c x) := by
  obtain ⟨P,u,t⟩ := g.collect _ _ _ h
  exact ⟨_,(respects_extends ..).mp (private_respects _ _ _),sign_sound u.2 u.private t⟩

theorem occurrence_read {d : Tree} (h : OccursWinning (readPair b p) expand d)
    (e : d.right.left = oracleCode) (u : supplied b d.right.right = true) :
    Asserts (polarity d) (p (sourceAt b d.right.right)) :=
  ((h.unfold .nil).1 e).1 u

theorem signed_sound (h : signedWin false p s c x) : Asserts s (truth 0 p c x) := by
  apply sign_sound (P := OccursWinning (readPair false p) expand) _ _ ⟨_,h,(task_single ..).mpr rfl⟩
  · intro d u a
    exact (u.unfold a).2
  intro u y e
  have t := occurrence_read e rfl rfl
  rw [polarity_eq] at t
  exact t

theorem signed_split (h : signedWin b p true (node 2 c c) x) :
    ∃ t, OccursWinning (readPair b p) expand (requestAt t c x) := by
  have e : OccursWinning (readPair b p) expand (requestAt true (node 2 c c) x) :=
    ⟨_,h,(task_single ..).mpr rfl⟩
  obtain ⟨y,a,t⟩ := (e.unfold .nil).2
  rw [expand_eq] at a
  change y = requestAt false c x ∨ y = requestAt true c x at a
  rcases a with rfl|rfl
  · exact ⟨false,t⟩
  exact ⟨true,t⟩

theorem definite_iff (p : Predicate) :
    (∀ c x, truth 0 p c x → signedWin false p true c x) ↔ Definite p := by
  constructor
  · intro h c x
    have t : truth 0 p (node 2 c c) x := by
      rw [node,first_order_truth]
      exact id
    obtain ⟨s,u⟩ := signed_split (h _ _ t)
    have read : ReadsCorrectly (OccursWinning (readPair false p) expand) p := by
      intro a z e
      have m := occurrence_read e rfl rfl
      rw [polarity_eq] at m
      exact m
    have a := sign_sound (fun _ v y => (v.unfold y).2) read u
    cases s
    · exact .inr a
    exact .inl a
  exact fun e _ _ t => (respects_same _).signed e t

def rejectCode (p : Predicate) (x : Tree) := signedWin false p false x x

theorem missed_dual (p : Predicate) (c : Tree)
    (h : ∀ x, truth 0 p c x ↔ rejectCode p x) :
    ¬truth 0 p c c ∧ ¬signedWin false p false c c ∧ ¬Definite p := by
  have no : ¬truth 0 p c c := fun t => signed_sound ((h c).mp t) t
  have miss : ¬signedWin false p false c c := fun e => no ((h c).mpr e)
  exact ⟨no,miss,fun d => miss ((respects_same _).signed d no)⟩

theorem no_first_order_reject (u : Definite p) {F : Operator} (h : Describes 0 F) :
    ¬∀ x, F p x ↔ rejectCode p x := by
  obtain ⟨c,e⟩ := h
  exact fun t => (missed_dual p c (fun x => (e p x).trans (t x))).2.2 u

end OathKernel
