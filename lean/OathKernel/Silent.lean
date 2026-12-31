import OathKernel.Pairing

namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {X : Type} {S : System X Bool Unit} {x y : X} {b : Bool} {n : Nat}

def ListsTurns (S : System X Bool Unit) (f : X → Option Bool → List X) :=
  ∀ x e y, y ∈ f x e ↔ S.turn x e y

def SilentOrder (S : System X Bool Unit) (y x : X) := S.turn x none y
def Internal (S : System X Bool Unit) (x y : X) := ∃ n, Path S x n [] y
def EmitsOne (S : System X Bool Unit) (x : X) (b : Bool) (y : X) :=
  ∃ n, Path S x n [b] y

theorem internal_step : Internal S x y ↔ y = x ∨ ∃ z, S.turn x none z ∧ Internal S z y := by
  constructor
  · rintro ⟨_,p⟩
    generalize eq : ([] : List Bool) = w at p
    cases p with
    | nil => exact .inl rfl
    | @cons _ _ _ a _ _ h t =>
      cases a with
      | none =>
        rw [event, List.nil_append] at eq
        subst_vars
        exact .inr ⟨_,h,_,t⟩
      | some => contradiction
  rintro (rfl|⟨_,p,_,q⟩)
  · exact ⟨0,.nil⟩
  exact ⟨_,.cons p q⟩

theorem emits_split : EmitsOne S x b y ↔
    ∃ u v, Internal S x u ∧ S.turn u (some b) v ∧ Internal S v y := by
  constructor
  · rintro ⟨_,p⟩
    generalize eq : [b] = w at p
    induction p with
    | nil => contradiction
    | @cons _ _ _ a _ tail h t ih =>
      cases a with
      | none =>
        obtain ⟨u,v,⟨_,l⟩,e,r⟩ := ih eq
        exact ⟨u,v,⟨_,.cons h l⟩,e,r⟩
      | some a =>
        change b :: [] = a :: tail at eq
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨_,_,⟨0,.nil⟩,h,_,t⟩
  rintro ⟨_,_,⟨_,l⟩,t,_,r⟩
  exact ⟨_,l.join (.cons t r)⟩

def roundsTest (g : X → Bool → List X) : Nat → X → Bool
  | 0, _ => true
  | n+1, x => (g x false).any (roundsTest g n) && (g x true).any (roundsTest g n)

theorem roundsTest_exact {g : X → Bool → List X} (done : ∀ x, S.done x ())
    (e : ∀ x b y, y ∈ g x b ↔ EmitsOne S x b y) (n : Nat) (x : X) :
    roundsTest g n x = true ↔ Tried S n x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | succ n ih =>
    rw [roundsTest,Bool.and_eq_true,tried_step (done x)]
    have atBit (b : Bool) : (g x b).any (roundsTest g n) = true ↔
        ∃ y l, Path S x l [b] y ∧ Tried S n y := by
      simp only [List.any_eq_true,e,ih,EmitsOne]
      exact ⟨fun ⟨y,⟨l,p⟩,t⟩ => ⟨y,l,p,t⟩,fun ⟨y,l,p,t⟩ => ⟨y,⟨l,p⟩,t⟩⟩
    rw [atBit,atBit]
    constructor
    · rintro ⟨u,v⟩ b
      cases b
      · exact u
      exact v
    exact fun h => ⟨h false,h true⟩


end OathKernel
