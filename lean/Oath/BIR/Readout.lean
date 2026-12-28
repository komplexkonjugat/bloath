import Oath.BIR.Support
import Oath.BIR.Equiv
import Oath.BIR.CheckedRoots
import Oath.BIR.Generic.CallEdits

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
  cases e : BIR.Equiv.pair g with
  | none => simp [e] at good
  | some ij =>
    obtain ⟨i,j⟩ := ij
    simp only [e,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨⟨⟨⟨⟨_,lib⟩,s⟩,loops⟩,first⟩,second⟩,root⟩ := good
    have l := signed_of_checked h (library_of_checked h lib) s
    exact ⟨p,q,d,f,da,db,pub,c.sound (read.bodies h first) h l (Loop.pins_of_checked h loops)
      ra rb first second root⟩

open Generic

private theorem Scalar.recursiveBodies {c : Generic.Scalar.Bounded}
    (read : Scalar D d f) (h : Generic.Checked m D)
    (a : bodyAt m 202 = some c.domain) (b : bodyAt m 203 = some c.function) : c.ReadsAt D d f := by
  exact fun x =>
    ⟨((h.body a).conv.fn _).symm.trans (read x).1,
     ((h.body b).conv.fn _).symm.trans (read x).2⟩

theorem recursive {c : Generic.Scalar.Bounded} (ok : checkGraph fuel g = true)
    (selected : scalarReady g roles = true) (accepted : validateRecursive c src budget g = true) :
    ∃ p plan d f, V31.decodeModule src = some p ∧ Recursion.layout p c.name = some plan ∧
      Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate d f p plan.signature := by
  obtain ⟨_,_,_,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨d,f,pub,read⟩ := scalar_read h (Bool.and_eq_true_iff.mp selected).2
  obtain ⟨p,plan,b,dec,sig,walk,good⟩ := Recursion.linked accepted
  obtain ⟨head,roles⟩ := Bool.and_eq_true_iff.mp good
  have checked := checked_interface h
  obtain ⟨lib,loops,pins⟩ := Recursion.checked_extensions checked (Bool.and_eq_true_iff.mp head).2
  obtain ⟨_,_,dom,fn,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp roles).2
  exact ⟨p,plan,d,f,dec,sig,pub,(Recursion.Bounded.sound c checked
    (read.recursiveBodies checked dom fn) lib loops pins walk roles).2⟩

theorem recursivePair {c : Recursion.Comparison} (ok : checkGraph fuel g = true)
    (selected : scalarReady g roles = true) (accepted : validateRecursivePair c a b budget g = true) :
    ∃ p q l r d f, V31.decodeModule a = some p ∧ V31.decodeModule b = some q ∧
      Recursion.Side.Linked p c.left.name budget l ∧ Recursion.Side.Linked q c.right.name budget r ∧
      Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate p q l.signature r.signature d f := by
  obtain ⟨_,_,_,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨d,f,pub,read⟩ := scalar_read h (Bool.and_eq_true_iff.mp selected).2
  obtain ⟨p,l,da,la,more⟩ := Recursion.Side.linked accepted
  obtain ⟨q,r,db,lb,good⟩ := Recursion.Side.linked more
  obtain ⟨⟨i,j⟩,_,good⟩ := (Option.any_eq_true ..).mp good
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨_,ext⟩,left⟩,right⟩,root⟩ := good
  have checked := checked_interface h
  obtain ⟨lib,loops,pins⟩ := Recursion.checked_extensions checked ext
  obtain ⟨_,_,dom,fn,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp left).2
  exact ⟨p,q,l,r,d,f,da,db,la,lb,pub,c.sound checked (read.recursiveBodies checked dom fn)
    lib loops pins la lb left right root⟩

theorem recursiveEdit {c : Generic.Scalar.Bounded} (ok : checkGraph fuel g = true)
    (selected : scalarReady g roles = true) (accepted : validateRecursive c src budget g = true)
    (edit : Batch.validate [r] src dst = true) :
    ∃ p plan d f, V31.decodeModule src = some p ∧ Recursion.layout p c.name = some plan ∧
      Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate d f p plan.signature ∧
      V31.decode dst = some (Batch.candidate p.image [r]) ∧ Batch.Exact p.image [r] src dst ∧
      ∀ n, d n = true → Equivalent p.image.code (Batch.candidate p.image [r]).code
        (Generic.Scalar.start plan.signature (Generic.Scalar.Bounded.inputs n) .frozen) := by
  obtain ⟨p,plan,d,f,dec,sig,pub,good⟩ := recursive ok selected accepted
  obtain ⟨candidate,exact,_⟩ := good.admitted.2.2.edited dec edit
  exact ⟨p,plan,d,f,dec,sig,pub,good,candidate,exact,
    fun n yes => ((good.point n yes).2.edited dec edit).2.2⟩

theorem recursiveReferenceEdit {c : Reference.Request} (ok : checkGraph fuel g = true)
    (accepted : validateRecursiveReference c ref src budget g = true)
    (edit : Batch.validate [row] src dst = true) :
    ∃ p q l r, V31.decodeModule ref = some p ∧ V31.decodeModule src = some q ∧
      Recursion.Side.Linked p c.reference budget l ∧ Recursion.Side.Linked q c.implementation budget r ∧
      Recursion.Direct.Adequate c p q l.signature r.signature ∧
      V31.decode dst = some (Batch.candidate q.image [row]) ∧ Batch.Exact q.image [row] src dst ∧
      ∀ n, c.interval.inside n = true → Equivalent q.image.code (Batch.candidate q.image [row]).code
        (Generic.Scalar.start r.signature (Generic.Scalar.Bounded.inputs n) .frozen) := by
  obtain ⟨p,q,l,r,da,db,la,lb,good⟩ := checked_recursive_reference ok accepted
  obtain ⟨_,_,fin⟩ := good.admitted.2
  obtain ⟨candidate,exact,_⟩ := fin.edited db edit
  refine ⟨p,q,l,r,da,db,la,lb,good,candidate,exact,?_⟩
  intro n inside
  obtain ⟨_,_,run⟩ := (good.point n inside).2
  exact (run.edited db edit).2.2

end Oath.BIR.Public
