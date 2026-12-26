import Oath.BIR.ReferenceEntry
import Oath.BIR.Counter
import Oath.BIR.Release

/- A Direct Blood-Reference Oath has no mathematical specification slot.
   The last theorem compares the two actual computations. Private imports
   may supply a common invariant or value, but cannot select either run,
   the interval, the word types, or the admission witness. -/
namespace Oath.BIR.Reference
open Term Model

structure Request where
  reference : List Nat
  implementation : List Nat
  input : Ty
  result : Ty
  interval : Interval
  witness : Nat

def Interval.code (d : Interval) (a : Term) :=
  glob 16 ⋆ lessEq (compact d.lo) a ⋆ lessEq a (compact d.hi)

theorem Interval.truth (l : Signed D) (d : Interval) (x : Nat) :
    Truth D (d.code (numeral x)) (d.inside x) :=
  l.base.both (l.base.le (l.supported.number d.lo) (.refl _))
    (l.base.le (.refl _) (l.supported.number d.hi))

namespace Request
variable (c : Request)

def shape (p q : Program) :=
  c.input.width ≥ 8 ∧ c.result.width ≥ 8 ∧ p.params = [c.input] ∧ q.params = p.params ∧
  p.result = c.result ∧ q.result = p.result ∧ p.name = c.reference ∧ q.name = c.implementation ∧
  c.interval.hi < 2 ^ c.input.bits

instance (p q : Program) : Decidable (c.shape p q) := by unfold shape; infer_instance

def guard := some (Test.fits c.input (.input 0))
def family (t : Computation) (a : Term) := (t.check c.guard).family 202 .signed (arguments a Z)

def entry (u v : Computation) :=
  N ⇒' holdsT (c.interval.code ♯0) ⇒' (glob 216 ⋆ c.family u ♯1 ⋆ c.family v ♯1)

def libraries (g : Graph) (recursive : Bool) :=
  let base := if recursive then 2 else 1
  g[0]?.any (fun b => b.deps.isEmpty && b.spec.length == 202) &&
  g[1]?.any (fun b => b.deps == [0] && b.spec.length == 17) &&
  (!recursive || g[2]?.any (fun b => b.deps == [1] && b.spec.length == 21)) &&
  g.getLast?.any (fun b => b.spec.length == 1 && b.deps.head? == some base)

def validate (a b : List Nat) (g : Graph) :=
  let m := Graph.statements g
  (linkRun .frozen a).any fun (p,u) =>
    (linkRun .frozen b).any fun (q,v) =>
      libraries g (u.recursive || v.recursive) && pinned m && signedPins m && Loop.pinned m 202 &&
      u.extensions m 202 && v.extensions m 202 && decide (c.shape p q) &&
      domain p c.interval c.input && c.interval.inside c.witness &&
      decide (theoremAt m (m.length-1) = some (c.entry u v))

def Agree (p q : Program) (x : Nat) :=
  ∃ n, Completes p .frozen (inputs x 0) (.normal n) ∧ Completes q .frozen (inputs x 0) (.normal n)

structure Adequate (c : Request) (p q : Program) : Prop where
  signature : c.shape p q
  point : ∀ x, c.interval.inside x = true → x < 2^c.input.bits ∧ Agree p q x
  outside : ∀ x, x < 2^c.input.bits → c.interval.inside x = false →
    Completes p .contract (inputs x 0) .denied
  admitted : c.interval.inside c.witness = true ∧ Agree p q c.witness

private theorem instance_goal (l : Signed D) (h : Has D f (c.entry u v))
    (inside : c.interval.inside x = true) :
    ∃ t, Has D t (glob 216 ⋆ c.family u (numeral x) ⋆ c.family v (numeral x)) := by
  have dom := c.interval.truth l x
  rw [inside] at dom
  rw [← sub_var (c.entry u v)] at h
  have first := h.ap (numeral_has D x)
  have root := first.ap (x := con .refl ⋆ B ⋆ c.interval.code (numeral x))
    (by simp only [Interval.code,lessEq,sub,sub_compact,push]; exact l.base.holds_intro dom)
  simp only [family,sub,Computation.sub_family,arguments_sub,push,Z] at root
  exact ⟨_,root⟩

theorem sound (l : Signed D) (loops : Loop.Pins D 202)
    (left : Computation.Pins D 202 u) (right : Computation.Pins D 202 v)
    (ra : Computation.Matches p .frozen u) (rb : Computation.Matches q .frozen v)
    (shape : c.shape p q) (d : domain p c.interval c.input = true)
    (live : c.interval.inside c.witness = true) (h : Has D f (c.entry u v)) :
    c.Adequate p q := by
  have point (x) (inside : c.interval.inside x = true) : x < 2^c.input.bits ∧ Agree p q x := by
    obtain ⟨_,goal⟩ := c.instance_goal l h inside
    have args := arguments_denote D x 0
    have a := Computation.family_denotes l.base (left.check _) l.supported args
      (Computation.well_formed ra c.guard)
    have b := Computation.family_denotes l.base (right.check _) l.supported args
      (Computation.well_formed rb c.guard)
    obtain ⟨_,_,yes,other,eq⟩ := loops.equalRuns l.base goal a b
    have fin := Computation.normal ra yes
    have alt := Computation.normal rb other
    rw [← eq] at alt
    have upper := of_decide_eq_true (Bool.and_eq_true_iff.mp inside).2
    exact ⟨Nat.lt_of_le_of_lt upper shape.2.2.2.2.2.2.2.2,_,fin,alt⟩
  exact ⟨shape,point,fun _ => excluded d,live,(point _ live).2⟩

/-- No interpretation premise. The actual compiled reference defines
    the answer. Both sides terminate normally and have that unique answer. -/
theorem checkGraph_adequate (ok : checkGraph fuel g = true) (accept : c.validate a b g = true) :
    ∃ p q, decode a = some p ∧ decode b = some q ∧ c.Adequate p q := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,u,da,ra,more⟩ := linked_run accept
  obtain ⟨q,v,db,rb,good⟩ := linked_run more
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,lib⟩,s⟩,loops⟩,left⟩,right⟩,shape⟩,d⟩,live⟩,root⟩ := good
  have l := signed_of_checked h (library_of_checked h lib) s
  exact ⟨p,q,da,db,c.sound l (Loop.pins_of_checked h loops)
    (Computation.pins_of_checked h left) (Computation.pins_of_checked h right)
    ra rb shape d live (checked_root h root)⟩

theorem refuse (da : decode a = some p) (db : decode b = some q)
    (inside : c.interval.inside x = true) (bad : ¬ Agree p q x)
    (ok : checkGraph fuel g = true) : c.validate a b g = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨_,_,ha,hb,result⟩ := c.checkGraph_adequate ok accepted
  cases Option.some.inj (ha.symm.trans da)
  cases Option.some.inj (hb.symm.trans db)
  exact bad (result.point x inside).2

theorem mismatch (a : Executes p .frozen (inputs x 0) r)
    (b : Executes q .frozen (inputs x 0) s) (ne : r ≠ s) : ¬ Agree p q x := by
  rintro ⟨_,left,right⟩
  exact ne ((left.2.2 _ a).trans (right.2.2 _ b).symm)

theorem fault (h : Executes p .frozen (inputs x 0) o)
    (bad : ∀ n, o ≠ .normal n) : ¬ Agree p q x := by
  rintro ⟨_,left,_⟩
  exact bad _ (left.2.2 _ h)

theorem diverges (h : Diverges (step p .frozen 0) (start p (inputs x 0))) : ¬ Agree p q x := by
  rintro ⟨_,left,_⟩
  exact left.2.1 h

def baseline := {c with implementation := c.reference}

-- A disagreement uses the reference's own totality theorem. Recompute
-- both observations; a gap or exhausted execution cannot be a failure.
def validateCounter (x expected : Nat) (bad : Failure) (a b : List Nat) (g : Graph) (steps : Nat) :=
  c.baseline.validate a a g && c.interval.inside x &&
  (linkRun .frozen a).any fun (p,_) =>
    (linkRun .frozen b).any fun (q,_) =>
      decide (c.shape p q ∧ expected < 2^c.result.bits ∧
        (match bad with
         | .mismatch want got => decide (want = expected ∧ got < 2^c.result.bits ∧ want ≠ got)
         | .trap .. => true) = true ∧
        runSteps p .frozen 0 steps (start p (inputs x 0)) = some (.normal expected) ∧
        runSteps q .frozen 0 steps (start q (inputs x 0)) = some bad.outcome)

theorem checkGraph_refutes {bad : Failure} (ok : checkGraph fuel g = true)
    (valid : c.validateCounter x expected bad a b g steps = true) :
    (∃ p q, decode a = some p ∧ decode b = some q ∧ c.baseline.Adequate p p ∧
      c.shape p q ∧ c.interval.inside x = true ∧
      Completes p .frozen (inputs x 0) (.normal expected) ∧
      Completes q .frozen (inputs x 0) bad.outcome ∧ .normal expected ≠ bad.outcome) ∧
    ∀ k candidate, checkGraph k candidate = true → c.validate a b candidate = false := by
  obtain ⟨first,runs⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨checked,inside⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨p,_,da,_,rest⟩ := linked_run runs
  obtain ⟨q,_,db,_,facts⟩ := linked_run rest
  obtain ⟨shape,_,ne,left,right⟩ := of_decide_eq_true facts
  obtain ⟨_,_,ha,hb,result⟩ := c.baseline.checkGraph_adequate ok checked
  cases Option.some.inj (ha.symm.trans da)
  cases Option.some.inj (hb.symm.trans da)
  have wrong : Outcome.normal expected ≠ bad.outcome := by
    cases bad with
    | trap => nofun
    | mismatch want got =>
      have h := of_decide_eq_true ne
      exact fun e => h.2.2 (h.1.trans (Outcome.normal.inj e))
  have l := runSteps_sound left
  have r := runSteps_sound right
  exact ⟨⟨p,q,da,db,result,shape,inside,completes l,completes r,wrong⟩,
    fun _ _ => c.refuse da db inside (mismatch l r wrong)⟩

theorem optimized (ok : checkGraph fuel g = true) (accept : c.validate a b g = true)
    (edit : Opt.validate r b dst = true) :
    ∃ p q z, decode a = some p ∧ decode b = some q ∧ decode dst = some z ∧ q ≠ z ∧
      c.Adequate p q ∧ ∀ x, c.interval.inside x = true →
        ∃ n, Completes p .frozen (inputs x 0) (.normal n) ∧
          Completes z .frozen (inputs x 0) (.normal n) ∧
          Opt.Preservation (step q .frozen 0) (step z .frozen 0) (start q (inputs x 0)) n
            (fun s => r.site.Active s → r.edit.Defined (fun _ => []) s) := by
  obtain ⟨p,q,da,db,result⟩ := c.checkGraph_adequate ok accept
  obtain ⟨_,z,_,_,old,new,change⟩ := Opt.validated edit
  cases Option.some.inj (old.symm.trans db)
  refine ⟨_,_,_,da,db,new,change.nonidentity,result,?_⟩
  intro x inside
  obtain ⟨n,ref,original⟩ := (result.point x inside).2
  obtain ⟨after,allVisits⟩ := change.preserve original.1
  exact ⟨n,ref,completes after,allVisits⟩

-- The original comparison already binds both ABI types. For a restricted
-- interval, independently recognize the *implementation's* entry denial.
-- Signed words have additional representations outside this machine.
def coversExport (q : Program) :=
  decide (c.input.width ≥ 8 ∧ c.input ≠ .i64) &&
    (decide (c.interval = ⟨0,2^c.input.width-1⟩) || domain q c.interval c.input)

theorem covers (full : c.coversExport q = true) (change : Opt.Change q z j e)
    (word : x < 2^c.input.width) (out : c.interval.inside x = false) :
    SameDenial q z j x := by
  obtain ⟨ty,h⟩ := Bool.and_eq_true_iff.mp full
  rcases Bool.or_eq_true_iff.mp h with all | selected
  · simp [of_decide_eq_true all,Interval.inside,Nat.le_sub_one_of_lt word] at out
  · exact entry_denial selected (by simpa [Ty.bits,(of_decide_eq_true ty).2] using word) out change

def ExportResult (r : Opt.Request) (p q z : Program) (x : Nat) :=
  if c.interval.inside x then
    ∃ n, Completes p .frozen (inputs x 0) (.normal n) ∧
      Completes q .frozen (inputs x 0) (.normal n) ∧
      Completes z .frozen (inputs x 0) (.normal n) ∧
      Opt.Preservation (step q .frozen 0) (step z .frozen 0)
        (start q (inputs x 0)) n (fun s => r.site.Active s → r.edit.Defined (fun _ => []) s)
  else SameDenial q z r.site x

open Opt.Release in
theorem bound (ok : checkGraph fuel g = true) (accept : c.validate ref src g = true)
    (full : (decode src).any c.coversExport = true) (edit : Opt.validate r src dst = true)
    (link : pair annotated scalar t r src dst before after = true) :
    ∃ p a b, decode ref = some p ∧ scalar before = some a ∧ scalar after = some b ∧
      a.target = t.platform ∧ b.target = t.platform ∧
      {r with target := t.platform}.apply a before = some after ∧ a.image ≠ b.image ∧
      c.Adequate p a.image ∧ ∀ x, x < 2^c.input.width → c.ExportResult r p a.image b.image x := by
  obtain ⟨p,q,z,hp,old,new,ne,adequate,result⟩ := c.optimized ok accept edit
  obtain ⟨_,_,_,_,verify,edited,change⟩ := Opt.validated edit
  cases Option.some.inj (verify.symm.trans old)
  cases Option.some.inj (edited.symm.trans new)
  simp only [old,Option.any_some] at full
  simp only [pair,Bool.and_eq_true] at link
  obtain ⟨⟨⟨_,first⟩,second⟩,wire⟩ := link
  obtain ⟨a,x,u,h⟩ := scalar_link first old
  obtain ⟨b,y,v,k⟩ := scalar_link second new
  rw [x] at wire
  refine ⟨p,a,b,hp,x,y,u,v,of_decide_eq_true wire,?_,h.symm ▸ adequate,?_⟩
  · rwa [h,k]
  rw [h,k]
  intro i word
  unfold ExportResult
  split
  case isFalse out => exact c.covers full change word (Bool.eq_false_iff.mpr out)
  rename_i inside
  obtain ⟨n,hr,hz,visits⟩ := result i inside
  obtain ⟨m,hm,hq⟩ := (adequate.point i inside).2
  cases Outcome.normal.inj (hr.2.2 _ hm.1)
  exact ⟨_,hr,hq,hz,visits⟩

end Request
end Oath.BIR.Reference
