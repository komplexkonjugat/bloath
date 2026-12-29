import Oath.Ground.Bridge
import Oath.BIR.Generic.Machine

namespace Oath.Ground

variable {A B C I O E F T S U : Type}

/- A stage consumes the complete subject and its own evidence. The two
   checks must use the very same middle subject, including its inputs,
   environment requirements and observation policy. -/
abbrev Build (A B : Type) := A → B → Prop
abbrev Check (A B E : Type) := A → B → E → Bool

def Accepted (v : Check A B E) : Build A B := fun x y => ∃ e, v x y e = true
def Upon (p q : Build A B) := ∀ x y, p x y → q x y

def link (v : Check A B E) (w : Check B C F) : Check A C (B × E × F) :=
  fun x z h => v x h.1 h.2.1 && w h.1 z h.2.2

def chain (p : Build A B) (q : Build B C) : Build A C := fun x z => ∃ y, p x y ∧ q y z

variable {v : Check A B E} {w : Check B C F} {p : Build A B} {q : Build B C}

theorem compose {r : Build A C} (left : Upon (Accepted v) p) (right : Upon (Accepted w) q)
    (bind : ∀ x y z, p x y → q y z → r x z) : Upon (Accepted (link v w)) r := by
  rintro x z ⟨⟨y,e,f⟩,ok⟩
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact bind x y z (left x y ⟨e,a⟩) (right y z ⟨f,b⟩)

-- Coverage of emitted pairs is a separate obligation from soundness.
theorem composeAll (left : Upon p (Accepted v)) (right : Upon q (Accepted w)) :
    Upon (chain p q) (Accepted (link v w)) := by
  rintro x z ⟨y,a,b⟩
  obtain ⟨e,h⟩ := left x y a
  obtain ⟨f,g⟩ := right y z b
  exact ⟨⟨y,e,f⟩,Bool.and_eq_true_iff.mpr ⟨h,g⟩⟩

theorem mismatched :
    let same : Check Bool Bool Unit := fun x y _ => decide (x = y)
    Accepted same false false ∧ Accepted same true true ∧ ¬Accepted (link same same) false true := by
  refine ⟨⟨(),rfl⟩,⟨(),rfl⟩,?_⟩
  rintro ⟨⟨_|_,_,_⟩,h⟩ <;> exact Bool.false_ne_true h

structure Spec (I O : Type) where
  dom : I → Prop
  obs : I → O → Prop

def Refines (s t : Spec I O) := ∀ i, s.dom i → t.dom i ∧ ∀ o, t.obs i o → s.obs i o
def Produces (s : Spec I O) := ∀ i, s.dom i → ∃ o, s.obs i o

theorem Refines.trans {s t u : Spec I O} (h : Refines s t) (g : Refines t u) : Refines s u := by
  intro i input
  obtain ⟨mid,f⟩ := h i input
  obtain ⟨last,k⟩ := g i mid
  exact ⟨last,fun o e => f o (k o e)⟩

theorem stages {a : A → Spec I O} {b : B → Spec I O} {c : C → Spec I O}
    (left : Upon (Accepted v) (fun x y => Refines (a x) (b y)))
    (right : Upon (Accepted w) (fun y z => Refines (b y) (c z))) :
    Upon (Accepted (link v w)) (fun x z => Refines (a x) (c z)) :=
  compose left right (fun _ _ _ => Refines.trans)

def fixed (x : Bool) : Spec Unit Bool := ⟨fun _ => True,fun _ y => y = x⟩
def loose (s t : Spec I O) := ∀ i, s.dom i → ∀ o, t.obs i o → s.obs i o

theorem lostDomain :
    let closed : Spec Unit Bool := ⟨fun _ => False,fun _ _ => False⟩
    loose (fixed true) closed ∧ loose closed (fixed false) ∧ ¬loose (fixed true) (fixed false) :=
  ⟨fun _ _ _ h => h.elim,fun _ h => h.elim,fun h => Bool.false_ne_true (h () trivial false rfl)⟩

theorem silence :
    let t : Spec Unit Bool := ⟨fun _ => True,fun _ _ => False⟩
    Refines (fixed true) t ∧ ¬Produces t :=
  ⟨fun _ _ => ⟨trivial,fun _ h => h.elim⟩,fun h => (h () trivial).elim fun _ e => e⟩

variable {a : T → T → Prop} {b : S → S → Prop} {c : U → U → Prop}

/-- Check safety after any number of individual target edges. This includes
    stops inside a block, independently of the final observation. -/
theorem prefixes (l : Link a b) (k : Link b c) {t v : T} {s : S} {u : U} {n : Nat}
    (h : l.rel t s) (g : k.rel s u) (ok : T → Prop) (source : U → Prop)
    (safe : ∀ {m z}, Path c u m z → source z)
    (obs : ∀ {x y z}, l.rel x y → k.rel y z → source z → ok x)
    (p : Path a t n v) : ok v := by
  obtain ⟨_,_,q,r,_⟩ := track l h p
  obtain ⟨_,_,w,f,_⟩ := track k g q
  exact obs r f (safe w)

/-- Both matchers must progress. Compose their cofinal cuts along the
    same middle run so that the trace is preserved across both stages. -/
theorem chainForever (l : Link a b) (k : Link b c)
    (outer : Matcher a b l.rel l.rank) (inner : Matcher b c k.rel k.rank)
    (target : T → List E) (middle : S → List E) (source : U → List E)
    (one : ∀ {x y}, l.rel x y → target x = middle y)
    (two : ∀ {y z}, k.rel y z → middle y = source z)
    (run : Nat → T) {s : S} {u : U} (h : l.rel (run 0) s) (g : k.rel s u)
    (edges : ∀ n, a (run n) (run (n+1))) :
    ∃ (src : Nat → U) (cut : Nat → Nat), src 0 = u ∧ (∀ n, c (src n) (src (n+1))) ∧
      cut 0 = 0 ∧ (∀ n, cut n ≤ cut (n+1)) ∧ (∀ i, ∃ n, i ≤ cut n) ∧
      ∀ n, target (run n) = source (src (cut n)) := by
  obtain ⟨mid,f,rfl,step,x⟩ := forever l outer target middle one run h edges
  obtain ⟨src,d,start,move,y⟩ := forever k inner middle source two mid g step
  have mono {i j : Nat} (le : i ≤ j) : d i ≤ d j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (y.mono _)
  refine ⟨src,fun n => d (f n),start,move,?_,fun n => mono (x.mono n),?_,
    fun n => (x.trace n).trans (y.trace _)⟩
  · exact (congrArg d x.zero).trans y.zero
  · intro i
    obtain ⟨j,le⟩ := y.cofinal i
    obtain ⟨n,bound⟩ := x.cofinal j
    exact ⟨n,Nat.le_trans le (mono bound)⟩

/-- Every accepted hint has to justify the claim for every admissible
    original subject with that same observable key. -/
theorem hints {xs : List A} {key : A → B} {valid : A → Prop} {check : B → E → Bool} :
    (∀ a ∈ xs, ∀ h, check (key a) h = true → valid a) ↔
      ∀ k h, check k h = true → ∀ a ∈ xs, key a = k → valid a := by
  constructor
  · rintro sound _ h ok a mem rfl
    exact sound a mem h ok
  · exact fun sound a mem h ok => sound _ h ok a mem rfl

-- A lowering retains a four-byte stride and erases signedness. The high
-- bit reverses the sign of the decoded word on one member of the fibre.
def nonnegative (a : Nat × Bool) :=
  0 ≤ (⟨32,a.2⟩ : BIR.Generic.Integer).value 0x80000000

theorem erasedSign (check : Nat → E → Bool)
    (sound : ∀ a ∈ [(4,false),(4,true)], ∀ h, check a.1 h = true → nonnegative a) (h : E) :
    nonnegative (4,false) ∧ ¬nonnegative (4,true) ∧ check 4 h = false := by
  have bad : ¬nonnegative (4,true) := by unfold nonnegative; decide
  refine ⟨by unfold nonnegative; decide,bad,?_⟩
  apply Bool.eq_false_iff.mpr
  intro ok
  exact bad ((hints (key := Prod.fst)).mp sound _ h ok (4,true) (.tail _ (.head _)) rfl)

end Oath.Ground
