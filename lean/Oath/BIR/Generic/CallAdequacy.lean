import Oath.BIR.Generic.CallDenotation
import Oath.BIR.Generic.Family
import Oath.Graph

/- The consumer recovers both regions from the same linked image.
   The proof supplies a depth for each application. Neither an invariant
   nor a ranking function is part of the link or the public interface. -/
namespace Oath.BIR.Generic.Recursion
open Scalar Term Model
set_option backward.match.sparseCases false

def Body.quotePath (b : Body) (mode : Mode) (base : Nat) (enc : Encoding) (pre : Scalar.Pred) : Family :=
  ⟨fun ρ => b.family mode base enc ρ pre,b.guarded mode pre,fun _ _ => b.sub_family⟩

theorem quote_sound (walk : reconstruct p plan budget = some b) (pins : Pins D base) :
    (b.quotePath mode base enc pre).Sound D enc p plan.signature mode pre := by
  constructor
  · intro _ _ L support args
    exact b.denotes L pins support args
  · intro x k bad
    simp only [Body.quotePath,Body.guarded,bad,Bool.false_eq_true,ite_false]
  · intro x k e small answer
    simp only [Body.quotePath,Body.guarded] at answer
    split at answer
    · exact reconstruct_sound walk small answer
    · contradiction

namespace Contract
variable (c : Scalar.Contract)

def roots (b : Body) := (b.quotePath .contract 219 c.enc c.pre.defined).contract c

def accepts (a : Link) (m : Module) :=
  c.inScope && c.wide && decide (c.shape a.plan.signature) && c.post.pins m true &&
    compactPins m && Loops.pinned m 202 && pinned m 219 && (roots c a.body).matches m

def validate (wire : List Nat) (budget : Nat) (m : Module) :=
  (recover wire c.name budget).any fun a => accepts c a m

theorem adequate (h : Checked m D) (ok : validate c wire budget m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ layout p c.name = some plan ∧
      c.Adequate p plan.signature := by
  obtain ⟨p,plan,b,dec,sig,walk,ok⟩ := linked ok
  simp only [accepts,Scalar.Contract.inScope,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,valid⟩,_⟩,wide⟩,shape⟩,postPins⟩,compact⟩,loops⟩,pins⟩,checked⟩ := ok
  obtain ⟨L,entry,admission⟩ := h.roots checked
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true compact
  have e : Support D c.enc := by
    rw [Scalar.Contract.enc,ite_eq_left wide]
    exact ⟨h.body mul,compact_denotes L (h.body even) (h.body odd),by nofun⟩
  exact ⟨p,plan,dec,sig,Family.contract_sound h L (Loops.pins_of_checked h loops) postPins e shape
    (witness_represents valid) (quote_sound walk (pins_of_checked h pins)) entry admission⟩
end Contract

-- A combined graph relocates each pair of roots separately. In particular
-- it is insufficient to compare only the final two statements of the DAG.
def publicLibraries (g : Graph) :=
  (V31.nth g 0).any (fun b => b.deps.isEmpty && b.spec.length == 202) &&
  (V31.nth g 1).any (fun b => b.deps == [0] && b.spec.length == 2)

def libraries (g : Graph) (calls := true) :=
  publicLibraries g &&
  (V31.nth g 2).any (fun b => b.deps == [0] && b.spec.length == 17) &&
  (!calls || (V31.nth g 3).any (fun b => b.deps == [2] && b.spec.length == 21))

def signedLibrary (m : Module) :=
  libraryPins m && compactPins m &&
    decide (bodyAt m 194 = some signedBound ∧ bodyAt m 198 = some onDomainBody)

theorem signed_checked (h : Checked m D) (ok : signedLibrary m = true) : Signed D := by
  simp only [signedLibrary,Bool.and_eq_true,compactPins,decide_eq_true_eq] at ok
  obtain ⟨⟨lib,even,odd,mul⟩,bound,onDom⟩ := ok
  have L : Library D := by
    intro s
    have listed : s ∈ Symbol.all := by cases s <;> decide
    exact h.body (of_decide_eq_true (List.all_eq_true.mp lib s listed))
  exact ⟨L,h.body even,h.body odd,h.body mul,h.body bound,h.body onDom⟩

def extensions (m : Module) (base := 204) (calls := true) :=
  signedLibrary m && Loops.pinned m base && (!calls || pinned m (base+17))

theorem pair_extensions {calls : Bool} (h : Checked m D) (ok : extensions m base calls = true) :
    Signed D ∧ Loop.Pins D base ∧ (calls = true → Pins D (base+17)) := by
  obtain ⟨head,more⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lib,loops⟩ := Bool.and_eq_true_iff.mp head
  refine ⟨signed_checked h lib,Loops.pins_of_checked h loops,?_⟩
  intro yes
  rw [yes] at more
  exact pins_of_checked h more

theorem checked_extensions (h : Checked m D) (ok : extensions m base = true) :
    Signed D ∧ Loop.Pins D base ∧ Pins D (base+17) := by
  obtain ⟨lib,loops,calls⟩ := pair_extensions h ok
  exact ⟨lib,loops,calls rfl⟩

def Body.frozen (b : Body) := b.quotePath .frozen 221 .signed Family.representation

namespace Bounded
variable (c : Scalar.Bounded) {value : Nat → Nat}

def rootsAt (g : Graph) (m : Module) (i : Nat) (l : Layout) (b : Body) :=
  let j := Graph.start g i
  let r := b.frozen.bounded c
  (V31.nth g i).any (fun s => s.spec.length == 2 && s.deps.take 3 == [1,2,3]) &&
    decide (c.witness < 2^63 ∧ Scalar.Bounded.shape l ∧
      bodyAt m 202 = some c.domain ∧ bodyAt m 203 = some c.function ∧
      rootAt m j = some r.entry ∧ rootAt m (j+1) = some r.live)

-- The aggregate adapter supplies the relocation of the very graph it
-- checked. The constructive interface uses its derived module directly.
def validate (wire : List Nat) (budget : Nat) (g : Graph) (m : Module) :=
  (recover wire c.name budget).any fun a =>
    libraries g && extensions m && rootsAt c g m (g.length-1) a.plan.signature a.body

theorem sound (h : Checked m D) (spec : c.ReadsAt D dom value)
    (lib : Signed D) (loops : Loop.Pins D 204) (pins : Pins D 221)
    (walk : reconstruct p plan budget = some b)
    (ok : rootsAt c g m i plan.signature b = true) :
    Red D (glob 202) c.domain ∧ c.Adequate dom value p plan.signature := by
  obtain ⟨_,sig,d,fn,entry,live⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  exact ⟨h.body d,Family.bounded_sound h lib loops spec (h.body d) (h.body fn) sig
    (quote_sound walk pins) (h.root entry) (h.root live)⟩

theorem adequate (h : Checked m D) (spec : c.Interprets dom value)
    (ok : validate c wire budget g m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ layout p c.name = some plan ∧
      c.Adequate dom value p plan.signature := by
  obtain ⟨p,plan,b,dec,sig,walk,ok⟩ := linked ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨_,ext⟩,roles⟩ := ok
  obtain ⟨lib,loops,pins⟩ := checked_extensions h ext
  exact ⟨p,plan,dec,sig,(sound c h (spec lib) lib loops pins walk roles).2⟩
end Bounded

end Oath.BIR.Generic.Recursion
