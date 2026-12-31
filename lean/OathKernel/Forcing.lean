import OathKernel.GameCode

/- A nonempty family of possible future interpretations can stand in for
   one completed hidden predicate. A read commits to its answer at all
   extensions. Every challenge must be answerable after any extension,
   with permission to extend again. This interpretation is exact even
   when there is no selected infinite sequence of answers. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

structure Worlds (W : Type) (p : Predicate) where
  le : W → W → Prop
  refl : ∀ w, le w w
  trans : ∀ {w v u}, le w v → le v u → le w u
  value : W → Predicate
  extendsAt : ∀ w, Extends p (value w)

variable {W : Type} {p : Predicate} (K : Worlds W p)

def Known (s : Bool) (x : Tree) (w : W) :=
  ∀ v, K.le w v → Asserts s (K.value v x)

def Often (w : W) (P : W → Prop) :=
  ∀ v, K.le w v → ∃ u, K.le v u ∧ P u

def Defends (P : W → Predicate) (w : W) (d : Tree) :=
  (d.right.left = oracleCode → Known K (polarity d) d.right.right w) ∧
  ∀ a, Often K w (fun v => ∃ y, expand d a y ∧ P v y)

def Settled (P : W → Predicate) := ∀ w d, P w d → Defends K P w d

def Possible (w : W) (d : Tree) := ∃ P u, Settled K P ∧ K.le u w ∧ P u d

def Supports (s : Bool) (c x : Tree) (w : W) := Possible K w (requestAt s c x)

variable {K} {w v : W} {s : Bool} {c x d : Tree} {A B : W → Prop}

theorem Known.later (h : Known K s x w) (e : K.le w v) : Known K s x v :=
  fun _ a => h _ (K.trans e a)

theorem Often.later (h : Often K w A) (e : K.le w v) : Often K v A :=
  fun _ a => h _ (K.trans e a)

theorem Often.now (h : Often K w A) : ∃ v, K.le w v ∧ A v := h w (K.refl _)

theorem Often.comp (h : Often K w A) (g : ∀ v, K.le w v → A v → Often K v B) :
    Often K w B := by
  intro u e
  obtain ⟨v,k,a⟩ := h _ e
  obtain ⟨t,l,b⟩ := (g v (K.trans e k) a).now
  exact ⟨t,K.trans k l,b⟩

theorem Often.map (h : Often K w A) (g : ∀ v, A v → B v) : Often K w B := by
  intro u e
  obtain ⟨v,k,a⟩ := h _ e
  exact ⟨v,k,g v a⟩

theorem Possible.later (h : Possible K w d) (e : K.le w v) : Possible K v d := by
  obtain ⟨P,u,t,k,a⟩ := h
  exact ⟨P,u,t,K.trans k e,a⟩

theorem Supports.later (h : Supports K s c x w) (e : K.le w v) : Supports K s c x v :=
  Possible.later h e

theorem possible_settled (K : Worlds W p) : Settled K (Possible K) := by
  rintro w d ⟨P,u,g,e,a⟩
  have f := g u d a
  refine ⟨fun h => (f.1 h).later e,fun b => ((f.2 b).later e).map ?_⟩
  rintro v ⟨y,t,r⟩
  exact ⟨y,t,P,v,g,K.refl _,r⟩

theorem possible_eq : Possible K w d ↔ Defends K (Possible K) w d := by
  refine ⟨possible_settled K w d,fun t => ?_⟩
  let P := Defends K (Possible K)
  refine ⟨P,w,?_,K.refl _,t⟩
  intro u z h
  refine ⟨h.1,fun a => (h.2 a).map ?_⟩
  rintro v ⟨y,e,b⟩
  exact ⟨y,e,possible_settled K _ _ b⟩

theorem supports_eq : Supports K s c x w ↔
    (c = oracleCode → Known K s x w) ∧
      ∀ a, Often K w (fun v => ∃ y, expandSigned s c x a y ∧ Possible K v y) := by
  rw [Supports,possible_eq,Defends,polarity_eq,expand_eq]
  rfl

theorem Possible.wins (h : Possible K w d) :
    Win (signedBoard true p) (singletonTask d) := by
  let inv := fun l => ∃ v, ∀ e, hasTask l e = true → Possible K v e
  refine win_by (P := inv) ?_ ⟨w,fun e b => (task_single ..).mp b ▸ h⟩
  rintro l ⟨v,i⟩ a
  have split : presentPair l a ∨ ¬presentPair l a := by unfold presentPair; exact Decidable.em _
  rcases split with z|z
  · have u := possible_eq.mp (i _ z.1)
    have t := possible_eq.mp (i _ z.2)
    have ok : readPair true p a.left a.right.left := by
      intro e
      have r := u.1 e v (K.refl _)
      constructor
      · intro b
        rwa [← (respects_extends ..).mpr (K.extendsAt v) _ b]
      intro j same
      have y := t.1 j v (K.refl _)
      rw [← same] at y
      exact sign_unique r y
    obtain ⟨w',f,y,r,m⟩ := (u.2 a.right.right).now
    refine ⟨.fork y l,.inl ⟨z,ok,r,rfl⟩,w',fun e b => ?_⟩
    rcases (task_cons ..).mp b with rfl|b
    · exact m
    exact (i _ b).later f
  exact ⟨l,.inr ⟨z,rfl⟩,v,i⟩

abbrev WinningLists (p : Predicate) := {l : Tree // Win (signedBoard true p) l}

def listedTask {p : Predicate} (w : WinningLists p) : Predicate := fun d => hasTask w.val d = true

def futures (p : Predicate) : Worlds (WinningLists p) p where
  le u v := ∀ d, listedTask u d → listedTask v d
  refl _ _ := id
  trans h g _ t := g _ (h _ t)
  value w := privateInterpretation true p (listedTask w)
  extendsAt _ := (respects_extends ..).mp (private_respects _ _ _)

theorem pair_in_list {u : WinningLists p} {d e : Tree}
    (h : listedTask u d) (k : listedTask u e) : readPair true p d e := by
  obtain ⟨_,m,_⟩ := win_step.mp u.property (triple d e .nil)
  exact (task_expands m h k).1

theorem futures_settled (p : Predicate) : Settled (futures p) listedTask := by
  intro u d t
  constructor
  · intro j v e
    have a := e _ t
    change Asserts _ (privateInterpretation true p (listedTask v) d.right.right)
    rw [privateInterpretation]
    split
    next h => exact (pair_in_list a a j).1 h
    next =>
      cases s : polarity d
      · intro b
        have bad := (pair_in_list a b j).2 rfl rfl
        rw [s,polarity_eq] at bad
        contradiction
      have root : d = requestAt true oracleCode d.right.right := by
        have z : d.left = .nil := of_decide_eq_true s
        cases d with
        | nil => contradiction
        | fork i k =>
          cases k with
          | nil => contradiction
          | fork r x =>
            change r = oracleCode at j
            change i = .nil at z
            rw [z,j]
            rfl
      exact (congrArg (listedTask v) root).mp a
  intro a v e
  have h := e _ t
  obtain ⟨y,b,q⟩ := win_step.mp v.property (triple d d a)
  obtain ⟨_,r,m⟩ := task_expands b h h
  exact ⟨⟨y,q⟩,task_grows b,_,r,m⟩

theorem forcing_exact (p : Predicate) (s : Bool) (c x : Tree) :
    signedWin true p s c x ↔ ∃ (W : Type) (K : Worlds W p) (w : W), Supports K s c x w := by
  constructor
  · intro h
    let u : WinningLists p := ⟨_,h⟩
    exact ⟨_,futures p,u,listedTask,u,futures_settled p,(futures p).refl u,
      (task_single ..).mpr rfl⟩
  rintro ⟨_,_,_,a⟩
  exact Possible.wins a

end OathKernel
