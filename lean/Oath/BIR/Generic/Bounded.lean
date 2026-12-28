import Oath.BIR.Generic.Adequacy

/- A bounded nonnegative i64 claim has a different boundary from an
   exact contract. Representation is a guard on the run, under the
   consumer's domain. A requires trap cannot discharge the claim. -/
namespace Oath.BIR.Generic.Scalar
open Term Model
set_option backward.match.sparseCases false

structure Bounded where
  name : List Nat
  domain : Term
  function : Term
  witness : Nat

namespace Bounded
variable (c : Bounded)

def ReadsAt (D : Defs) (dom : Nat → Bool) (value : Nat → Nat) :=
  ∀ n,
    Truth D (c.domain ⋆ numeral n) (dom n) ∧ Denotes D (c.function ⋆ numeral n) (value n)

def Interprets (dom : Nat → Bool) (value : Nat → Nat) :=
  ∀ {D : Defs}, Signed D → c.ReadsAt D dom value

def inputs (n : Nat) : Inputs := fun i => if i = 0 then n else 0
def args (t : Term) : Vars := fun i => if i = 0 then t else Z

theorem denotes (h : Denotes D t n) : ∀ i, Denotes D (args t i) (inputs n i) := by
  intro i
  cases i with
  | zero => exact h
  | succ => exact .refl _

def path (a : Link) : Path :=
  .guard (position a.signature (initial a.signature)) (.fits .i64 (.input 0)) a.path

def roots (t : Path) : Roots :=
  let w := compact c.witness
  let post := lam N (ident N ♯0 (glob 203 ⋆ ♯1))
  ⟨N ⇒' glob 198 ⋆ (glob 202 ⋆ ♯0) ⋆ post ⋆ render .frozen .signed (args ♯0) t,
   glob 101 ⋆ (glob 202 ⋆ w) ⋆ render .frozen .signed (args w) t⟩

def shape (l : Layout) := l.params.map Prod.snd = [.i64] ∧ l.result = .i64
instance (l : Layout) : Decidable (shape l) := by unfold shape; infer_instance

def accepts (a : Link) (m : Module) :=
  compactPins m && decide (c.witness < 2^63 ∧ shape a.signature ∧
    bodyAt m 194 = some signedBound ∧ bodyAt m 198 = some onDomainBody ∧
    bodyAt m 202 = some c.domain ∧ bodyAt m 203 = some c.function) &&
  (c.roots (path a)).matches m

def validate (bytes : List Nat) (fuel : Nat) (m : Module) :=
  (recover bytes c.name fuel).any fun a => c.accepts a m

def Returns (p : V31.Module) (l : Layout) (n v : Nat) :=
  n < 2^63 ∧ Execution p.image.code (start l (inputs n) .frozen) (.returned (.word v))

structure Adequate (c : Bounded) (dom : Nat → Bool) (value : Nat → Nat)
    (p : V31.Module) (l : Layout) : Prop where
  signature : shape l
  point : ∀ n, dom n = true → Returns p l n (value n)
  admitted : dom c.witness = true ∧ Returns p l c.witness (value c.witness)

private theorem specialize (h : Checked m D) (general : Has D f (c.roots t).entry) (n : Nat) :
    Has D (f ⋆ numeral n) (glob 198 ⋆ (glob 202 ⋆ numeral n) ⋆
      lam N (ident N ♯0 (glob 203 ⋆ shift 1 (numeral n))) ⋆
      render .frozen .signed (args (numeral n)) t) := by
  have root := h.applyPi general (numeral_typed D n)
  have arg : (fun i => sub (push (numeral n) var) (args ♯0 i)) = args (numeral n) := by
    funext i; cases i <;> rfl
  simp only [inst,sub,sub_render,arg,push,up] at root
  exact root

theorem sound (h : Checked m D) (lib : Signed D) (spec : c.ReadsAt D dom value)
    (domain : Red D (glob 202) c.domain) (fn : Red D (glob 203) c.function)
    (sig : shape l) (run : reconstruct p l fuel = some t)
    (general : Has D f (c.roots (path ⟨p,l,t⟩)).entry)
    (live : Has D g (c.roots (path ⟨p,l,t⟩)).live) : c.Adequate dom value p l := by
  let u := path ⟨p,l,t⟩
  have support : Support D .signed :=
    ⟨lib.mul,compact_denotes lib.base lib.bit0 lib.bit1,fun _ => lib.bound⟩
  have read (n) : Truth D (glob 202 ⋆ numeral n) (dom n) :=
    (domain.conv.fn _).trans (spec n).1
  have point (n) (yes : dom n = true) : Returns p l n (value n) := by
    have d := read n
    rw [yes] at d
    have eq := render_denotes (mode := .frozen) lib.base support (denotes (n := n) (.refl _)) u
    obtain ⟨normal,_,post⟩ := onDomain h lib.base lib.onDomain (c.specialize h general n) d eq
    let r := (observe .frozen (inputs n) u).value
    have val : Has D _ (ident N (numeral r) (glob 203 ⋆ inst (shift 1 (numeral n)) (numeral r))) :=
      post.cast (.root .beta)
    rw [inst_shift] at val
    have result : r = value n := h.nat val (.refl _) ((fn.conv.fn _).trans (spec n).2)
    have answer := Answer.returns normal
    rw [← result]
    obtain ⟨guard,rest⟩ := check_pass (g := some (.fits .i64 (.input 0))) (k := position l (initial l))
      (t := t) (x := inputs n) (mode := .frozen) answer
    have bound : n < 2^63 := of_decide_eq_true guard
    refine ⟨bound,reconstruct_sound run ?_ rest⟩
    rw [sig.1]
    intro i ty slot
    cases i with
    | zero => cases slot; exact bound
    | succ i => contradiction
  have w := support.literal c.witness
  have valid := (admitted h lib.base live ((Conv.arg _ w).trans (read c.witness))
    (render_denotes (mode := .frozen) lib.base support (denotes w) u)).1
  exact ⟨sig,point,valid,point _ valid⟩

theorem adequate (h : Checked m D) (spec : c.Interprets dom value) (ok : c.validate bytes fuel m = true) :
    ∃ p l, V31.decodeModule bytes = some p ∧ layout p c.name = some l ∧ c.Adequate dom value p l := by
  obtain ⟨p,l,t,dec,sig,run,ok⟩ := linked ok
  obtain ⟨head,roots⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pins,extra⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true pins
  obtain ⟨_,shape,bound,onDom,d,fn⟩ := of_decide_eq_true extra
  obtain ⟨L,entry,live⟩ := h.roots roots
  have lib : Signed D := ⟨L,h.body even,h.body odd,h.body mul,h.body bound,h.body onDom⟩
  exact ⟨p,l,dec,sig,c.sound h lib (spec lib) (h.body d) (h.body fn) shape run entry live⟩

end Bounded
end Oath.BIR.Generic.Scalar
