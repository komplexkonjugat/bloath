import Oath.Wasm.LLVM.Terms

/- A path records actual decisions and actual arithmetic replies. Looking
   up a reply needs the full canonical expression, including the format.
   The environment is extended only at a fresh reply variable. -/
namespace Oath.Wasm.LLVM
open BIR.Generic (FP Produced)
set_option backward.match.sparseCases false

structure Witness (p : Prop) : Type where
  down : p

abbrev Check (p : Prop) := Option (Witness p)
abbrev Build {α : Type} (p : α → Prop) := Option {a // p a}

theorem checked {p : Prop} {x : Check p} (h : x.isSome) : p := (x.get h).down

inductive Fact where
  | test (x : E) (taken : Bool)
  | produced (f : FP) (x : E) (i : Nat)
  deriving DecidableEq

def taken (n : Nat) := decide (n ≠ 0)

def Fact.holds (ρ : Env) : Fact → Prop
  | .test x b => taken (x.eval ρ) = b
  | .produced f x i => Produced f (x.eval ρ) ((E.reply f i).eval ρ)

def Fact.fresh (i : Nat) : Fact → Bool
  | .test x _ => x.fresh i
  | .produced f x j => x.fresh i && (E.reply f j).fresh i

abbrev Facts := List Fact
def TrueAt (Γ : Facts) (ρ : Env) := ∀ p ∈ Γ, p.holds ρ

theorem TrueAt.test {Γ ρ x b} (h : TrueAt Γ ρ) (eq : taken (x.eval ρ) = b) :
    TrueAt (.test x b :: Γ) ρ := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|m
  · exact eq
  · exact h _ m

theorem TrueAt.extend {Γ ρ x i f a} (h : TrueAt Γ ρ) (free : Γ.all (Fact.fresh i))
    (new : E.fresh i x) (small : a < 2^FP.width f) (reply : Produced f (x.eval ρ) a) :
    TrueAt (.produced f x i :: Γ) (E.extend ρ i a) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|m
  · rw [Fact.holds,E.stable _ _ _ new]
    simpa only [E.eval,E.extend,ite_true,Nat.mod_eq_of_lt small] using reply
  · have old := h p m
    have fr := List.all_eq_true.mp free _ m
    cases p with
    | test => rw [Fact.holds,E.stable _ _ _ fr]; exact old
    | produced =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp fr
      rw [Fact.holds,E.stable _ _ _ l,E.stable _ _ _ r]; exact old

def lookupTest (Γ : Facts) (x : E) :
    Build fun b => ∀ ρ, TrueAt Γ ρ → taken (x.eval ρ) = b :=
  if h : Fact.test x true ∈ Γ then some ⟨true,fun _ ok => ok _ h⟩
  else if h : Fact.test x false ∈ Γ then some ⟨false,fun _ ok => ok _ h⟩
  else none

def branch (Γ : Facts) (x : E) :
    Build fun b : Bool => ∀ ρ, TrueAt Γ ρ → x.eval ρ = b.toNat :=
  match x with
  | .num n =>
    if h : n = 0 then some ⟨false,fun _ _ => h⟩
    else if h : n = 1 then some ⟨true,fun _ _ => h⟩ else none
  | .bin .eq a (.num 0) => do
    let b ← lookupTest Γ a
    return ⟨!b.val,by
      intro ρ ok
      have e := b.property ρ ok
      rw [E.eval,Op.eval,E.eval,← e]
      by_cases z : a.eval ρ = 0
      · rw [z]; rfl
      · rw [decide_eq_false z,taken,decide_eq_true z]; rfl⟩
  | x => do
    if small : x.hi ≤ 1 then
      let b ← lookupTest Γ x
      return ⟨b.val,by
        intro ρ ok
        rw [← b.property ρ ok]
        by_cases z : x.eval ρ = 0
        · rw [z]; rfl
        · have one := Nat.le_antisymm (Nat.le_trans (x.bound ρ) small) (Nat.pos_of_ne_zero z)
          rw [one]; rfl⟩
    else none

def choice (Γ : Facts) (f : FP) (x : E) :
    Build fun y : E => ∀ ρ, TrueAt Γ ρ → Produced f (x.eval ρ) (y.eval ρ) := do
  let i ← (List.range Γ.length).find? fun i => decide (Fact.produced f x i ∈ Γ)
  if h : Fact.produced f x i ∈ Γ then return ⟨.reply f i,fun _ ok => ok _ h⟩
  else none

-- This is the same domain as the scalar neutral-operation rule. Even
-- within it, a constant elision requires a checked Produced witness.
namespace Neutral

def signaling (f : FP) (x : Nat) := f.infinity < f.mag x && f.mag x < f.nan
def domain (f : FP) (x : Nat) := x < 2^f.width && !signaling f x

def elide (f : FP) (k a b : Nat) :=
  domain f a && permits f (floatType f) (f.binary k a b) a (fun _ => canonicalPair f a b)

theorem allowed (h : elide f k a b) : domain f a ∧ Produced f (f.binary k a b) a :=
  ⟨(Bool.and_eq_true_iff.mp h).1,((scalar_choice f (f.binary_lt ..)).mp
    (permits_iff.mp (Bool.and_eq_true_iff.mp h).2)).produced⟩

theorem reject (h : signaling f a) (lt : k < 21) (b : Nat) :
    elide f k a b = false ∧ ¬Produced f (f.binary k a b) a := by
  constructor
  · simp [elide,domain,h]
  · obtain ⟨hi,lo⟩ := Bool.and_eq_true_iff.mp h
    have nan : f.binary k a b = f.nan := by
      unfold FP.binary
      dsimp only
      rw [ite_eq_right (Nat.not_le_of_lt lt),ite_eq_left (Or.inl (of_decide_eq_true hi))]
    rw [nan,Produced.quiet]
    exact fun q => Nat.not_le_of_lt (of_decide_eq_true lo) q.2

theorem required (small : a < 2^f.width) (lt : k < 21) (ok : Produced f (f.binary k a b) a) :
    domain f a := by
  cases h : signaling f a with
  | true => exact False.elim ((reject h lt b).2 ok)
  | false => rw [domain,h,decide_eq_true small]; rfl

end Neutral

def arithmetic (Γ : Facts) (f : FP) (k : Nat) (x y : E) :
    Build fun z : E => ∀ ρ, TrueAt Γ ρ →
      Produced f (f.binary k (x.eval ρ) (y.eval ρ)) (z.eval ρ) :=
  match x,y with
  | .num a,.num b =>
    if h : Neutral.elide f k a b then some ⟨.num a,fun _ _ => (Neutral.allowed h).2⟩
    else choice Γ f (.bin (.fp f k) (.num a) (.num b))
  | a,b => choice Γ f (.bin (.fp f k) a b)

end Oath.Wasm.LLVM
