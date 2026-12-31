import Oath.BIR.Generic.LoopRender

/- Only the transparent library and the two public roles are pinned.
   The proof may establish a visit bound using any invariant and ranking
   function. A Nat in the checked dependent pair is needed separately
   at each application of the entry and at the admission witness. -/
namespace Oath.BIR.Generic.Loops
open Scalar Term Model
set_option backward.match.sparseCases false

def pinned (m : Module) (base : Nat) :=
  Loop.Pin.all.all fun s => decide (bodyAt m (s.entry base).1 = some (s.entry base).2)

theorem pins_of_checked (h : Checked m D) (ok : pinned m base = true) : Loop.Pins D base := by
  intro s
  have listed : s ∈ Loop.Pin.all := by cases s <;> decide
  exact h.body (of_decide_eq_true (List.all_eq_true.mp ok s listed))

theorem witness (h : Checked m D) (proof : Has D t (Loop.existsNat P)) :
    ∃ k y, Has D y (inst P (numeral k)) := by
  obtain ⟨x,y,hx,hy⟩ := h.pair proof
  obtain ⟨k,eq⟩ := h.number hx
  exact ⟨k,y,hy.cast ((Conv.arg _ eq).trans (.root .beta))⟩

variable {D : Defs} {m : Module} {base : Nat}
variable (h : Checked m D) (L : Library D) (pins : Loop.Pins D base)
include h L pins

theorem finite (proof : Has D t (glob (base+3) ⋆ P ⋆ f)) (eq : Denotation D f r) :
    ∃ k, (r k).normal = true ∧ ∃ y, Has D y (P ⋆ numeral (r k).value) := by
  let body := glob (base+2) ⋆ shift 1 P ⋆ (shift 1 f ⋆ ♯0)
  have pack : Has D t (Loop.existsNat body) := proof.cast (two (pins .finite) P f).conv
  obtain ⟨k,y,hy⟩ := witness h pack
  change Has D y (glob (base+2) ⋆ inst (shift 1 P) (numeral k) ⋆
    (inst (shift 1 f) (numeral k) ⋆ numeral k)) at hy
  rw [inst_shift,inst_shift] at hy
  have pair : Has D y (andT (Loop.normal (f ⋆ numeral k)) (P ⋆ (glob 94 ⋆ (f ⋆ numeral k)))) :=
    hy.cast (two (pins .returns) _ _).conv
  obtain ⟨_,_,a,b⟩ := h.split L pair
  obtain ⟨normal,_,value⟩ := projections L (eq k)
  exact ⟨k,h.holds L a normal,_,b.cast (.arg P value)⟩

theorem terminates (proof : Has D t (glob (base+4) ⋆ d ⋆ P ⋆ f))
    (dom : Truth D d true) (eq : Denotation D f r) :
    ∃ k, (r k).normal = true ∧ ∃ y, Has D y (P ⋆ numeral (r k).value) := by
  have fn : Has D t (holdsT d ⇒' shift 1 (glob (base+3) ⋆ P ⋆ f)) :=
    proof.cast (three (pins .terminates) d P f).conv
  exact finite h L pins (h.implication fn (L.holds_intro dom)) eq

theorem exactRun (proof : Has D t (glob (base+5) ⋆ d ⋆ P ⋆ f))
    (dom : Truth D d b) (eq : Denotation D f r) :
    (b = true → ∃ k, (r k).normal = true ∧ ∃ y, Has D y (P ⋆ numeral (r k).value)) ∧
    (b = false → (r 0).excluded = true) := by
  have pair : Has D t (andT (glob (base+4) ⋆ d ⋆ P ⋆ f)
      (holdsT (glob 82 ⋆ d) ⇒' shift 1 (holdsT (glob 93 ⋆ (f ⋆ Z))))) :=
    proof.cast (three (pins .exactRun) d P f).conv
  obtain ⟨_,_,yes,no⟩ := h.split L pair
  constructor
  · rintro rfl; exact terminates h L pins yes dom eq
  · rintro rfl
    exact h.holds L (h.implication no (L.holds_intro (L.neg dom))) (projections L (eq 0)).2.1

theorem live (proof : Has D t (glob (base+6) ⋆ d ⋆ f))
    (dom : Truth D d b) (eq : Denotation D f r) :
    b = true ∧ ∃ k, (r k).normal = true := by
  let body := glob 101 ⋆ shift 1 d ⋆ (shift 1 f ⋆ ♯0)
  have pack : Has D t (Loop.existsNat body) := proof.cast (two (pins .live) d f).conv
  obtain ⟨k,y,hy⟩ := witness h pack
  change Has D y (glob 101 ⋆ inst (shift 1 d) (numeral k) ⋆
    (inst (shift 1 f) (numeral k) ⋆ numeral k)) at hy
  rw [inst_shift,inst_shift] at hy
  obtain ⟨a,n⟩ := admitted h L hy dom (eq k)
  exact ⟨a,k,n⟩

theorem equalRuns (proof : Has D t (glob (base+14) ⋆ left ⋆ right))
    (a : Denotation D left u) (b : Denotation D right v) :
    ∃ i j, (u i).normal = true ∧ (v j).normal = true ∧ (u i).value = (v j).value := by
  let body := Loop.existsNat (Loop.equal (shift 1 (shift 1 left) ⋆ ♯1) (shift 1 (shift 1 right) ⋆ ♯0))
  have pack : Has D t (Loop.existsNat body) := proof.cast (two (pins .equalRuns) left right).conv
  obtain ⟨i,y,hy⟩ := witness h pack
  have undo (s : Term) : sub (up (push (numeral i) var)) (shift 1 (shift 1 s)) =
      shift 1 s := by
    unfold shift
    rw [sub_rename,sub_rename,rename_as_sub]
    rfl
  change Has D y (Loop.existsNat (Loop.equal
    (sub (up (push (numeral i) var)) (shift 1 (shift 1 left)) ⋆ shift 1 (numeral i))
    (sub (up (push (numeral i) var)) (shift 1 (shift 1 right)) ⋆ ♯0))) at hy
  rw [undo,undo] at hy
  obtain ⟨j,z,hz⟩ := witness h hy
  change Has D z (Loop.equal (inst (shift 1 left) (numeral j) ⋆ inst (shift 1 (numeral i)) (numeral j))
    (inst (shift 1 right) (numeral j) ⋆ numeral j)) at hz
  rw [inst_shift,inst_shift,inst_shift] at hz
  obtain ⟨_,_,l,rest⟩ := h.split L hz
  obtain ⟨_,_,r,val⟩ := h.split L rest
  obtain ⟨nl,_,vl⟩ := projections L (a i)
  obtain ⟨nr,_,vr⟩ := projections L (b j)
  exact ⟨i,j,h.holds L l nl,h.holds L r nr,h.nat val vl vr⟩

end Oath.BIR.Generic.Loops
