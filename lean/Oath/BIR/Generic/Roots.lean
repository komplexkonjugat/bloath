import Oath.BIR.Generic.Render

/- Interface to the core logical relation. The only elimination rules
   needed from the model concern functions, pairs and ground equality.
   No assumption here mentions a program, certificate or contract. -/
namespace Oath.BIR.Generic
open Term Model
set_option backward.match.sparseCases false

def bodyAt (m : Module) (i : Nat) : Option Term := do
  let d ← V31.nth m i
  table i (← d.definition)

def rootAt (m : Module) (i : Nat) : Option Term := do
  let d ← V31.nth m i
  guard d.definition.isNone
  table i d.statement

structure Checked (m : Module) (D : Defs) : Prop where
  body : ∀ {i a}, bodyAt m i = some a → Red D (glob i) a
  root : ∀ {i a}, rootAt m i = some a → Has D (glob i) a
  applyPi : ∀ {f A P x}, Has D f (A ⇒' P) → Has D x A → Has D (f ⋆ x) (inst P x)
  pair : ∀ {t A P}, Has D t (con .sigma ⋆ A ⋆ P) → ∃ x y, Has D x A ∧ Has D y (P ⋆ x)
  number : ∀ {t}, Has D t N → ∃ n, Denotes D t n
  bit : ∀ {t a b v w}, Has D t (ident B a b) → Truth D a v → Truth D b w → v = w
  nat : ∀ {t a b i j}, Has D t (ident N a b) → Denotes D a i → Denotes D b j → i = j

structure Roots where
  entry : Term
  live : Term

def libraryPins (m : Module) :=
  Symbol.all.all fun s => decide (bodyAt m s.entry.1 = some s.entry.2)

def compactPins (m : Module) := decide (bodyAt m 125 = some doubleBody ∧
  bodyAt m 126 = some oddBody ∧ bodyAt m 127 = some productBody)

def Roots.matches (r : Roots) (m : Module) :=
  libraryPins m && decide (rootAt m (m.length-2) = some r.entry ∧ rootAt m (m.length-1) = some r.live)

namespace Checked
variable {m : Module} {D : Defs} (h : Checked m D)
include h

theorem roots {r : Roots} (ok : r.matches m = true) :
    Library D ∧ Has D (glob (m.length-2)) r.entry ∧ Has D (glob (m.length-1)) r.live := by
  obtain ⟨lib,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  refine ⟨?_,h.root a,h.root b⟩
  intro s
  have listed : s ∈ Symbol.all := by cases s <;> decide
  exact h.body (of_decide_eq_true (List.all_eq_true.mp lib s listed))

theorem ap (fn : Has D f (sub σ (pi A P))) (arg : Has D x (sub σ A)) :
    Has D (f ⋆ x) (sub (push x σ) P) := by
  rw [sub] at fn
  rw [← inst_up]
  exact h.applyPi fn arg

theorem implication (fn : Has D f (A ⇒' shift 1 P)) (arg : Has D x A) :
    Has D (f ⋆ x) P := by simpa only [inst_shift] using h.applyPi fn arg

variable (L : Library D)
include L

theorem split (proof : Has D t (andT A P)) : ∃ x y, Has D x A ∧ Has D y P := by
  have eq : Conv D (andT A P) (con .sigma ⋆ A ⋆ lam A (shift 1 P)) := (two (L .and) A P).conv
  obtain ⟨x,y,hx,hy⟩ := h.pair (proof.cast eq)
  have beta : Conv D (lam A (shift 1 P) ⋆ x) (inst (shift 1 P) x) := .root .beta
  rw [inst_shift] at beta
  exact ⟨x,y,hx,hy.cast beta⟩

theorem holds (proof : Has D t (holdsT a)) (c : Truth D a b) : b = true :=
  h.bit (proof.cast (one (L .holds) a).conv) c (.refl _)

theorem le (proof : Has D t (glob 23 ⋆ a ⋆ b)) (x : Denotes D a i) (y : Denotes D b j) :
    i ≤ j :=
  of_decide_eq_true (h.holds L (proof.cast (two (L .leType) a b).conv) (L.le x y))

theorem lt (proof : Has D t (glob 24 ⋆ a ⋆ b)) (x : Denotes D a i) (y : Denotes D b j) :
    i < j :=
  of_decide_eq_true (h.holds L (proof.cast (two (L .ltType) a b).conv) (L.lt x y))

theorem mean (proof : Has D t (glob 108 ⋆ a ⋆ b ⋆ c))
    (x : Denotes D a i) (y : Denotes D b j) (z : Denotes D c k) : Mean i j k := by
  have pair : Has D t (andT (andT (glob 23 ⋆ a ⋆ c) (glob 24 ⋆ c ⋆ b))
      (andT (ident N c (glob 52 ⋆ plus a b))
        (andT (glob 23 ⋆ (glob 56 ⋆ c) ⋆ plus a b)
          (glob 24 ⋆ plus a b ⋆ (S ⋆ (S ⋆ (glob 56 ⋆ c))))))) :=
    proof.cast (three (L .mean) a b c).conv
  obtain ⟨_,_,bounds,rest⟩ := h.split L pair
  obtain ⟨_,_,lo,hi⟩ := h.split L bounds
  obtain ⟨_,_,equal,inequalities⟩ := h.split L rest
  obtain ⟨_,_,lower,upper⟩ := h.split L inequalities
  have twice : Denotes D (glob 56 ⋆ c) (k+k) := (one (L .twice) c).conv.trans (L.add z z)
  exact ⟨h.le L lo x z,h.lt L hi z y,h.nat equal z (Scalar.half L (L.add x y)),
    h.le L lower twice (L.add x y),h.lt L upper (L.add x y) (.arg S (.arg S twice))⟩

end Checked

namespace Scalar
variable {D : Defs}

theorem numeral_typed (D : Defs) (n : Nat) : Has D (numeral n) N := by
  apply Has.ofNat
  induction n with
  | zero => exact .zero (.refl _)
  | succ n ih => exact .succ ih (.refl _)

theorem fit_proof (L : Library D) (small : n < 2^k) :
    Has D (con .refl ⋆ B ⋆ lessEq (numeral n) (glob 45 ⋆ numeral k))
      (glob 55 ⋆ numeral k ⋆ numeral n) := by
  have a := fits L (n := n) (k := k) (.refl _) (.refl _)
  rw [decide_eq_true small] at a
  have eq := (two (L .fits) (numeral k) (numeral n)).conv
  exact (L.holds_intro a).cast
    (eq.trans (two (L .leType) (numeral n) (glob 45 ⋆ numeral k)).conv).symm

theorem projections {a : Answer} (L : Library D) (eq : Conv D t a.pack) :
    Truth D (glob 92 ⋆ t) a.normal ∧ Truth D (glob 93 ⋆ t) a.excluded ∧
    Denotes D (glob 94 ⋆ t) a.value := by
  have rest : Conv D (proj .second B (andT B N) a.pack)
      (mkPair B N (boolean a.excluded) (numeral a.value)) := .root .snd
  exact ⟨(Conv.arg _ eq).trans ((one (L .normal) _).conv.trans (.root .fst)),
    (Conv.arg _ eq).trans ((one (L .excluded) _).conv.trans ((Conv.arg _ rest).trans (.root .fst))),
    (Conv.arg _ eq).trans ((one (L .value) _).conv.trans ((Conv.arg _ rest).trans (.root .snd)))⟩

variable {m : Module} {r : Answer} (h : Checked m D) (L : Library D)
include h L

theorem admitted (proof : Has D t (glob 101 ⋆ d ⋆ run)) (dom : Truth D d b)
    (eq : Conv D run r.pack) : b = true ∧ r.normal = true := by
  have pair : Has D t (andT (holdsT d) (holdsT (glob 92 ⋆ run))) :=
    proof.cast (two (L .admitted) d run).conv
  obtain ⟨_,_,a,p⟩ := h.split L pair
  exact ⟨h.holds L a dom,h.holds L p (projections L eq).1⟩

theorem correct (proof : Has D t (glob 105 ⋆ d ⋆ post ⋆ run)) (dom : Truth D d b)
    (eq : Conv D run r.pack) :
    r.normal = b ∧ r.excluded = !b ∧
      (b = true → ∃ p, Has D p (post ⋆ numeral r.value)) := by
  have pair : Has D t (andT (glob 100 ⋆ d ⋆ run)
      (holdsT d ⇒' shift 1 (post ⋆ (glob 94 ⋆ run)))) :=
    proof.cast (three (L .correct) d post run).conv
  obtain ⟨_,_,a,p⟩ := h.split L pair
  have total : Has D _ (andT (ident B (glob 92 ⋆ run) d)
      (ident B (glob 93 ⋆ run) (glob 82 ⋆ d))) := a.cast (two (L .total) d run).conv
  obtain ⟨_,_,n,e⟩ := h.split L total
  obtain ⟨normal,denied,value⟩ := projections L eq
  refine ⟨h.bit n normal dom,h.bit e denied (L.neg dom),?_⟩
  rintro rfl
  exact ⟨_,(h.implication p (L.holds_intro dom)).cast (.arg post value)⟩

theorem onDomain (pin : Red D (glob 198) onDomainBody)
    (proof : Has D t (glob 198 ⋆ d ⋆ post ⋆ run)) (dom : Truth D d true)
    (eq : Conv D run r.pack) : r.normal = true ∧ ∃ p, Has D p (post ⋆ numeral r.value) := by
  have f : Has D t (holdsT d ⇒' shift 1
      (andT (holdsT (glob 92 ⋆ run)) (post ⋆ (glob 94 ⋆ run)))) :=
    proof.cast (three pin d post run).conv
  obtain ⟨_,_,a,p⟩ := h.split L (h.implication f (L.holds_intro dom))
  obtain ⟨normal,_,value⟩ := projections L eq
  exact ⟨h.holds L a normal,_,p.cast (.arg post value)⟩

end Scalar
end Oath.BIR.Generic
