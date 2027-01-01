import Oath.BIR.Generic.LoopRanking
import Oath.BIR.Generic.LoopAdequacy
import Oath.BIR.Generic.Refuse

/- Fail closed at three different boundaries: the recovered frame,
   the exact quotation of each role, and the behavior of the original
   linked code. No package of untrusted loop annotations is accepted. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

theorem complete_of_reconstruct (ok : reconstruct p plan budget = some t) :
    complete plan.cuts t = true := by
  obtain ⟨⟨path,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  change (if complete plan.cuts path then some path else none) = some t at eq
  split at eq
  · cases eq; assumption
  · contradiction

theorem missing_backedge (mem : cut ∈ plan.cuts) (absent : backs cut t = false) :
    reconstruct p plan budget ≠ some t := by
  intro ok
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (complete_of_reconstruct ok)).2 cut mem
  rw [absent] at hit; contradiction

theorem stale_slot {cut : Cut} (h : Agrees l x s f u) (ok : cut.snapshot f = some xs)
    (get : cut.cells.lookup i = some k) (wrong : u.frame.get (.slot i) ≠ some old) :
    (k.variable i).datum x (transfer x s xs) ≠ old := by
  have read : cut.frame.get (.slot i) = some (k.variable i) := by simp [Cut.frame,get]
  have live := ((h.snapshot ok).live _ _ read).2
  intro eq
  rw [eq] at live
  exact wrong live

theorem missing_live {cut : Cut} {f : Store} (get : cut.cells.lookup i = some k)
    (missing : f.get (.slot i) = none) : cut.snapshot f = none := by
  unfold Cut.snapshot
  split
  · cases ok : gather f cut.cells with
    | none => rfl
    | some xs =>
      obtain ⟨_,read,_⟩ := gather_read (x := fun _ => 0) (s := emptyValues) ok get
      rw [missing] at read; contradiction
  · rfl

theorem wrong_extent {f : Store} (read : f.get (.slot slot) = some (.bytes n a)) (bad : n ≠ size) :
    bytes f slot size = none := by
  rw [bytes,read]
  change (if n = size then some a else none) = none
  exact ite_eq_right bad

theorem outside (bad : n ≤ i.eval x s) (b : Bounds) :
    (indexGuard i n b).eval x s = false := by
  apply Bool.eq_false_iff.mpr
  exact fun pass => Nat.not_lt_of_ge bad ((indexGuard_iff i n b).mp pass).2

theorem Contract.refuse_root {c : Scalar.Contract} (link : recover wire c.name budget = some a)
    (bad : WrongRoot m (Contract.roots c (Contract.path c a))) : Contract.validate c wire budget m = false := by
  rw [Contract.validate,link,Option.any_some,Contract.accepts,reject_root bad,Bool.and_false]

theorem Bounded.refuse_root {c : Scalar.Bounded} (link : recover wire c.name budget = some a)
    (bad : WrongRoot m (Bounded.roots c (Bounded.path a))) : Bounded.validate c wire budget m = false := by
  rw [Bounded.validate,link,Option.any_some,Bounded.accepts,reject_root bad,Bool.and_false]

theorem Contract.at_link {c : Scalar.Contract} (h : Checked m D) (dec : V31.decodeModule wire = some p)
    (sig : layout p c.name = some plan) (ok : Contract.validate c wire budget m = true) :
    c.Adequate p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := Contract.adequate c h ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem Contract.refuse_infinite {c : Scalar.Contract} (h : Checked m D)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (valid : Represents c.params x)
    (stream : Infinite p.image.code (Scalar.start plan.signature x .contract) seq) :
    Contract.validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,fin,_⟩ := ((Contract.at_link h dec sig ok).point x valid).total
  exact fin.terminates _ stream

theorem Bounded.at_link {c : Scalar.Bounded} (h : Checked m D) (spec : c.Interprets dom value)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (ok : Bounded.validate c wire budget m = true) : c.Adequate dom value p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := Bounded.adequate c h spec ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem Bounded.refuse {c : Scalar.Bounded} (h : Checked m D) (spec : c.Interprets dom value)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stop : Reachable p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) (.stop s e,w))
    (bad : e ≠ .returned (.word (value n))) : Bounded.validate c wire budget m = false :=
  Bool.eq_false_iff.mpr fun ok => bad (((Bounded.at_link h spec dec sig ok).point n yes).2.unique stop)

theorem Bounded.refuse_infinite {c : Scalar.Bounded} (h : Checked m D) (spec : c.Interprets dom value)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stream : Infinite p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) seq) :
    Bounded.validate c wire budget m = false :=
  Bool.eq_false_iff.mpr fun ok => ((Bounded.at_link h spec dec sig ok).point n yes).2.terminates _ stream

end Oath.BIR.Generic.Loops
