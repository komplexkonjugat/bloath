import Oath.BIR.Generic.Family

/- Contract and bounded consumers keep their original result predicates
   and initial configurations. The loop library starts after the machine
   library, or after the consumer's two relocated specification bodies. -/
namespace Oath.BIR.Generic.Loops
open Scalar Term Model
set_option backward.match.sparseCases false

def guarded (k : Site) (d : Scalar.Pred) (t : Path) : Path :=
  match d with
  | .lit true => t
  | _ => .guard k (.clause d) t

theorem guarded_eval (k : Site) (d : Scalar.Pred) (t : Path) :
    run mode x (guarded k d t) fuel = if d.eval x then run mode x t fuel else .fault := by
  unfold guarded
  split <;> rfl

def quotePath (mode : Mode) (base : Nat) (enc : Encoding) (t : Path) : Family :=
  ⟨fun ρ => family mode base enc ρ t,fun x => run mode x t,fun _ _ => sub_family t⟩

theorem quote_sound (walk : reconstruct p plan budget = some t) (pins : Loop.Pins D base)
    (k : Site) (d : Scalar.Pred) :
    (quotePath mode base enc (guarded k d t)).Sound D enc p plan.signature mode d := by
  constructor
  · intro _ _ L support args
    exact family_denotes _ L pins support args
  · intro x n bad
    simp only [quotePath,guarded_eval,bad,Bool.false_eq_true,ite_false]
  · intro x n e small answer
    simp only [quotePath,guarded_eval] at answer
    split at answer
    · exact reconstruct_sound walk small answer
    · contradiction

namespace Contract
variable (c : Scalar.Contract)

def path (a : Link) := guarded (site a.plan.signature (initial a.plan.signature)) c.pre.defined a.path

def goal (t : Path) (ρ : Vars) :=
  (quotePath .contract 202 c.enc t).goal c ρ

def roots (t : Path) : Roots :=
  (quotePath .contract 202 c.enc t).contract c

def accepts (a : Link) (m : Module) :=
  c.inScope && c.wide && decide (c.shape a.plan.signature) && c.post.pins m true && compactPins m && pinned m 202 &&
  (roots c (path c a)).matches m

def validate (wire : List Nat) (budget : Nat) (m : Module) :=
  (recover wire c.name budget).any fun a => accepts c a m

theorem goal_sub (t : Path) (σ ρ : Vars) :
    sub σ (goal c t ρ) = goal c t (fun j => sub σ (ρ j)) := by
  exact Family.goal_sub _ _ _ _

theorem sound (h : Checked m D) (L : Library D) (pins : Loop.Pins D 202)
    (postPins : c.post.pins m true = true)
    (support : Support D c.enc) (shape : c.shape plan.signature)
    (valid : Represents c.params (values c.witness)) (walk : reconstruct p plan budget = some t)
    (general : Has D f (roots c (path c ⟨p,plan,t⟩)).entry)
    (admission : Has D g (roots c (path c ⟨p,plan,t⟩)).live) : c.Adequate p plan.signature := by
  exact Family.contract_sound h L pins postPins support shape valid
    (quote_sound walk pins (site plan.signature (initial plan.signature)) c.pre.defined) general admission

theorem adequate (h : Checked m D) (ok : validate c wire budget m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ layout p c.name = some plan ∧
      c.Adequate p plan.signature := by
  obtain ⟨p,plan,t,dec,sig,walk,ok⟩ := linked ok
  simp only [accepts,Scalar.Contract.inScope,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,valid⟩,_⟩,wide⟩,shape⟩,postPins⟩,compact⟩,pins⟩,checked⟩ := ok
  obtain ⟨L,entry,admission⟩ := h.roots checked
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true compact
  have e : Support D c.enc := by
    rw [Scalar.Contract.enc,ite_eq_left wide]
    exact ⟨h.body mul,compact_denotes L (h.body even) (h.body odd),by nofun⟩
  exact ⟨p,plan,dec,sig,sound c h L (pins_of_checked h pins) postPins e shape
    (witness_represents valid) walk entry admission⟩

end Contract

namespace Bounded
open Scalar.Bounded
variable (c : Scalar.Bounded)

def path (a : Link) :=
  guarded (site a.plan.signature (initial a.plan.signature)) (.fits .i64 (.input 0)) a.path

def roots (t : Path) : Roots :=
  (quotePath .frozen 204 .signed t).bounded c

def accepts (a : Link) (m : Module) :=
  compactPins m && pinned m 204 && decide (c.witness < 2^63 ∧ shape a.plan.signature ∧
    bodyAt m 194 = some signedBound ∧ bodyAt m 198 = some onDomainBody ∧
    bodyAt m 202 = some c.domain ∧ bodyAt m 203 = some c.function) &&
  (roots c (path a)).matches m

def validate (wire : List Nat) (budget : Nat) (m : Module) :=
  (recover wire c.name budget).any fun a => accepts c a m

theorem sound (h : Checked m D) (lib : Signed D) (pins : Loop.Pins D 204) (spec : c.Interprets dom value)
    (domain : Red D (glob 202) c.domain) (fn : Red D (glob 203) c.function)
    (sig : shape plan.signature) (walk : reconstruct p plan budget = some t)
    (general : Has D f (roots c (path ⟨p,plan,t⟩)).entry)
    (admission : Has D g (roots c (path ⟨p,plan,t⟩)).live) :
    c.Adequate dom value p plan.signature := by
  exact Family.bounded_sound h lib pins (spec lib) domain fn sig
    (quote_sound walk pins (site plan.signature (initial plan.signature)) Family.representation) general admission

theorem adequate (h : Checked m D) (spec : c.Interprets dom value) (ok : validate c wire budget m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ layout p c.name = some plan ∧
      c.Adequate dom value p plan.signature := by
  obtain ⟨p,plan,t,dec,sig,walk,ok⟩ := linked ok
  obtain ⟨head,roles⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨extensions,extra⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨compact,pins⟩ := Bool.and_eq_true_iff.mp extensions
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true compact
  obtain ⟨_,shape,bound,onDom,d,fn⟩ := of_decide_eq_true extra
  obtain ⟨L,entry,admission⟩ := h.roots roles
  have lib : Signed D := ⟨L,h.body even,h.body odd,h.body mul,h.body bound,h.body onDom⟩
  exact ⟨p,plan,dec,sig,sound c h lib (pins_of_checked h pins) spec
    (h.body d) (h.body fn) shape walk entry admission⟩

end Bounded
end Oath.BIR.Generic.Loops
