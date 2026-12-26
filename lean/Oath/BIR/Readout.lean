import Oath.BIR.Support
import Oath.BIR.Equiv

/- The choice of a ground reading is a mathematical existence proof. No
   conversion test, sample evaluation or producer-supplied interpretation
   replaces the checked graph, the selected bodies or either theorem root. -/
namespace Oath.BIR.Public
open Term Model

def scalarRoles : Roles := [(202,N ⇒' B),(203,N ⇒' N)]

def scalarReady (g : Graph) (atSlots : List Occurrence) :=
  selectedAt g atSlots scalarRoles && ready (Graph.statements g) scalarRoles

def Scalar (D : Defs) (dom : Nat → Bool) (value : Nat → Nat) :=
  ∀ x, Truth D (glob 202 ⋆ numeral x) (dom x) ∧ Denotes D (glob 203 ⋆ numeral x) (value x)

theorem Scalar.unique (a : Scalar D d f) (b : Scalar D d' f') (x : Nat) :
    d x = d' x ∧ f x = f' x :=
  ⟨boolean_injective ((a x).1.symm.trans (b x).1),numeral_injective ((a x).2.symm.trans (b x).2)⟩

theorem scalar_read (h : Derives [] m ps E) (ok : accepts m u scalarRoles = true) :
    ∃ d f, Scalar (definitionAt m) d f ∧ Scalar (interpretation E) d f := by
  simp only [accepts,scalarRoles,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ok
  obtain ⟨cov,r,s⟩ := ok
  have dom (x : Nat) := canonical_bit ((has_role h r).applyPi (numeral_has _ x)).bit
  have val (x : Nat) := canonical_number ((has_role h s).applyPi (numeral_has _ x)).number
  let d x := Classical.choose (dom x)
  let f x := Classical.choose (val x)
  have read : Scalar (interpretation E) d f :=
    fun x => ⟨Classical.choose_spec (dom x),Classical.choose_spec (val x)⟩
  refine ⟨d,f,?_,read⟩
  have move := statement h cov
  intro x
  exact ⟨move.transport ⟨(Bool.and_eq_true_iff.mp r).1,uses_number u x⟩ (uses_bit u _) (read x).1,
         move.transport ⟨(Bool.and_eq_true_iff.mp s).1,uses_number u x⟩ (uses_number u _) (read x).2⟩

private theorem Scalar.bodies {c : Frozen} {t : Computation}
    (read : Scalar (interpretation E) d f) (h : Derives [] m ps E)
    (ok : c.rootsAt g m i p t = true) : c.ReadsAt (interpretation E) d f := by
  obtain ⟨_,_,a,b,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  exact fun x =>
    ⟨((checked_def h a).conv.fn _).symm.trans (read x).1,
     ((checked_def h b).conv.fn _).symm.trans (read x).2⟩

theorem scalar {c : Frozen} (ok : checkGraph fuel g = true)
    (selected : scalarReady g roles = true) (accepted : c.validate bytes g = true) :
    ∃ p d f, decode bytes = some p ∧ Scalar (definitionAt (Graph.statements g)) d f ∧
      c.Adequate d f p := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨d,f,publicRead,read⟩ := scalar_read h (Bool.and_eq_true_iff.mp selected).2
  obtain ⟨p,t,a,r,good⟩ := linked_run accepted
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨_,lib⟩,signed⟩,pins⟩,roots⟩ := good
  have l := signed_of_checked h (library_of_checked h lib) signed
  exact ⟨p,d,f,a,publicRead,
    (c.rootsAt_sound (read.bodies h roots) h l (Computation.pins_of_checked h pins) r roots).2⟩

theorem scalarPair {c : BIR.Equiv} (ok : checkGraph fuel g = true)
    (selected : scalarReady g roles = true) (accepted : c.validate a b g = true) :
    ∃ p q d f, decode a = some p ∧ decode b = some q ∧
      Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate p q d f := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨d,f,pub,read⟩ := scalar_read h (Bool.and_eq_true_iff.mp selected).2
  obtain ⟨p,u,da,ra,more⟩ := linked_run accepted
  obtain ⟨q,v,db,rb,good⟩ := linked_run more
  cases e : BIR.Equiv.pair g (u.recursive || v.recursive) with
  | none => simp [e] at good
  | some ij =>
    obtain ⟨i,j⟩ := ij
    simp only [e,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨⟨⟨⟨⟨⟨_,lib⟩,s⟩,loops⟩,calls⟩,first⟩,second⟩,root⟩ := good
    have l := signed_of_checked h (library_of_checked h lib) s
    exact ⟨p,q,d,f,da,db,pub,c.sound (read.bodies h first) h l (Loop.pins_of_checked h loops)
      (fun r => Calls.pins_of_checked h (calls r)) ra rb first second root⟩

end Oath.BIR.Public
