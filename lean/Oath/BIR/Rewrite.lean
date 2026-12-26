import Oath.BIR.Visits
import Oath.BIR.Readout
import Oath.BIR.ViewReadout

/- The consumer approves the original bytes and the graph separately.
   One transaction changes fixed-width tags at the parsed occurrence and
   independently decodes a *whole* candidate. No proof input selects an
   instruction, and an inferred operation is never a new candidate. -/
namespace Oath.BIR.Opt
open Wire

inductive Profile where
  | report | library
  deriving DecidableEq, Repr

structure Request where
  target : List Nat
  profile : Profile
  definition : Nat
  frame : Nat
  site : Site
  edit : Edit
  deriving DecidableEq, Repr

def Arithmetic.tag : Arithmetic → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .rem => 4

def Edit.tags : Edit → Nat × Nat
  | .binary _ _ op .. => (op.tag,op.tag+27)
  | _ => (0,1)

def Edit.roles : Edit → List Role
  | .binary .. => [.arithmetic]
  | .store .. => [.bounds]
  | .view .. | .load .. => [.ownership,.bounds]

-- Keep the wire policy narrower than the machine lemma. In particular,
-- a shift, an IndexMax, a wrapping operation and edits in leaves do not
-- belong to this version. The scalar translator requires literal division.
def enabled : Profile → Edit → Bool
  | .report, .binary _ .i64 op .. => op != .div
  | .report, .load .. | .report, .store .. => true
  | .library, .view .. | .library, .binary _ .u32 .add .. => true
  | _, _ => false

def suggest : Instr → Option Edit
  | .memory (.load d s i .checked o) => some (.load d s i o)
  | .memory (.store s i v .checked o) => some (.store s i v o)
  | .access (.index d s i .checked o) => some (.view d s i o)
  | .binary d t op false x y o => do
    let b ← match op with
      | .add => some Arithmetic.add
      | .sub => some .sub
      | .mul => some .mul
      | .div => some .div
      | .rem => some .rem
      | _ => none
    return .binary d t b x y o
  | _ => none

def Request.select (r : Request) (a : Annotated α) : Option (Region × Located) := do
  guard (r.definition = 0 ∧ r.frame = 0 ∧ r.target = a.target)
  guard (enabled r.profile r.edit)
  let f ← a.frames[r.frame]?
  guard (f.id = r.definition)
  let entry ← (← f.blocks[r.site.block]?)[r.site.pc]?
  guard (entry.op = r.edit.instr false)
  return (f,entry)

def validFields (n : Nat) (f : Region) (i : Located) (e : Edit) (src : List Nat) :=
  decide (f.first ≤ i.first ∧ i.first < i.stop ∧ i.stop ≤ f.stop ∧ f.stop ≤ n ∧
    i.fields.map Span.role = e.roles ∧ i.fields.Pairwise (fun a b => a.stop ≤ b.first)) &&
  i.fields.all fun s => decide (i.first ≤ s.first ∧ s.stop = s.first+1 ∧ s.stop ≤ i.stop ∧
    src[s.first]? = some e.tags.1)

def replace (src : List Nat) (tag : Nat) (fs : List Span) :=
  fs.foldl (fun bs s => bs.set s.first tag) src

def Request.apply (r : Request) (a : Annotated α) (src : List Nat) : Option (List Nat) := do
  let (f,i) ← r.select a
  guard (validFields src.length f i r.edit src)
  return replace src r.edit.tags.2 i.fields

theorem Request.coordinates {r : Request} {a : Annotated α}
    (hit : r.select a = some (f,i)) :
    r.definition = 0 ∧ r.frame = 0 ∧ r.target = a.target ∧ enabled r.profile r.edit ∧
    a.frames[r.frame]? = some f ∧ f.id = r.definition ∧
    (f.blocks[r.site.block]?.bind (·[r.site.pc]?)) = some i ∧ i.op = r.edit.instr false := by
  have test (p : Prop) [Decidable p] (x : Unit) : (guard p : Option Unit) = some x ↔ p := by
    cases x
    by_cases h : p <;> simp [guard,h]
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff,test,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,⟨a,b,c⟩,_,d,_,h,_,i,_,u,_,v,_,w,rfl,rfl⟩ := hit
  exact ⟨a,b,c,d,h,i,Option.bind_eq_some_iff.mpr ⟨_,u,v⟩,w⟩

theorem replace_length (src : List Nat) (tag : Nat) (fs : List Span) :
    (replace src tag fs).length = src.length := by
  induction fs generalizing src with
  | nil => rfl
  | cons s fs ih => exact (ih (src.set s.first tag)).trans List.length_set

theorem replace_elsewhere (src : List Nat) (tag : Nat) (other : ∀ s ∈ fs, s.first ≠ k) :
    (replace src tag fs)[k]? = src[k]? := by
  induction fs generalizing src with
  | nil => rfl
  | cons s fs ih =>
    exact (ih (src.set s.first tag) (fun x mem => other x (.tail _ mem))).trans
      (List.getElem?_set_ne (other s (.head _)))

theorem replace_here (src : List Nat) (tag : Nat) (lt : k < src.length)
    (here : ∃ s ∈ fs, s.first = k) : (replace src tag fs)[k]? = some tag := by
  induction fs generalizing src with
  | nil => simp at here
  | cons s fs ih =>
    by_cases next : ∃ t ∈ fs, t.first = k
    · exact ih (src.set s.first tag) (by simpa) next
    · have eq : s.first = k := by
        obtain ⟨t,mem,hit⟩ := here
        rcases List.mem_cons.mp mem with rfl | tail
        · exact hit
        · exact False.elim (next ⟨t,tail,hit⟩)
      subst k
      exact (replace_elsewhere (src.set s.first tag) tag
        (fun t mem h => next ⟨t,mem,h⟩)).trans (List.getElem?_set_self lt)

theorem Request.literal {r : Request} (ok : r.apply a src = some dst) :
    ∃ f i, r.select a = some (f,i) ∧ validFields src.length f i r.edit src = true ∧
      dst.length = src.length ∧
      (∀ s ∈ i.fields, src[s.first]? = some r.edit.tags.1 ∧ dst[s.first]? = some r.edit.tags.2) ∧
      (∀ k, (∀ s ∈ i.fields, s.first ≠ k) → dst[k]? = src[k]?) := by
  obtain ⟨⟨f,i⟩,atSite,rest⟩ := Option.bind_eq_some_iff.mp ok
  by_cases valid : validFields src.length f i r.edit src = true
  · simp only [valid,guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
      Option.some.injEq] at rest
    subst dst
    refine ⟨f,i,atSite,valid,replace_length _ _ _,?_,fun _ other => replace_elsewhere _ _ other⟩
    intro s mem
    have v := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 s mem)
    have old := v.2.2.2
    exact ⟨old,replace_here _ _ (List.getElem?_eq_some_iff.mp old).1 ⟨s,mem,rfl⟩⟩
  · simp only [guard,ite_eq_right valid] at rest; contradiction

-- Two independent tests: a literal reconstruction keeps even ignored
-- fields, and the complete decoded edit includes every plan and callee.
def validate (r : Request) (src dst : List Nat) :=
  (annotated src).any fun a =>
    decide (r.profile = .report ∧ r.apply a src = some dst ∧
      r.site.get a.image = some (r.edit.instr false) ∧
      decode dst = some (r.site.put a.image (r.edit.instr true)))

def validateView (r : Request) (src dst : List Nat) :=
  (Slice.annotated src).any fun a =>
    decide (r.profile = .library ∧ r.apply a src = some dst ∧
      r.site.get a.image.main = some (r.edit.instr false) ∧
      Slice.decode dst = some {a.image with main := r.site.put a.image.main (r.edit.instr true)})

theorem validated (h : validate r src dst = true) :
    ∃ a q, annotated src = some a ∧ r.apply a src = some dst ∧
      decode src = some a.image ∧ decode dst = some q ∧ Change a.image q r.site r.edit := by
  obtain ⟨a,atSrc,v⟩ := Slice.any_ok h
  obtain ⟨_,wire,old,new⟩ := of_decide_eq_true v
  exact ⟨a,_,atSrc,wire,by rw [← erase_decode,atSrc]; rfl,new,old,rfl⟩

theorem validatedView (h : validateView r src dst = true) :
    ∃ a q, Slice.annotated src = some a ∧ r.apply a src = some dst ∧
      Slice.decode src = some a.image ∧ Slice.decode dst = some q ∧
      Change a.image.main q.main r.site r.edit ∧ q.leaves = a.image.leaves := by
  obtain ⟨a,atSrc,v⟩ := Slice.any_ok h
  obtain ⟨_,wire,old,new⟩ := of_decide_eq_true v
  exact ⟨a,_,atSrc,wire,by rw [← Slice.erase_decode,atSrc]; rfl,new,⟨old,rfl⟩,rfl⟩

theorem changed (h : validate r src dst = true) : src ≠ dst := by
  rintro rfl
  obtain ⟨_,_,_,_,a,b,c⟩ := validated h
  exact c.nonidentity (Option.some.inj (a.symm.trans b))

theorem changedView (h : validateView r src dst = true) : src ≠ dst := by
  rintro rfl
  obtain ⟨_,_,_,_,a,b,c,_⟩ := validatedView h
  exact c.nonidentity (congrArg Slice.Image.main (Option.some.inj (a.symm.trans b)))

def ScalarResult (r : Request) (p q : Program) (d : Nat → Bool) (f : Nat → Nat) :=
  p ≠ q ∧ ∀ x, d x = true →
    let args := inputs x 0
    Completes p .frozen args (.normal (f x)) ∧ Completes q .frozen args (.normal (f x)) ∧
    Preservation (step p .frozen 0) (step q .frozen 0) (start p args) (f x)
      (fun s => r.site.Active s → r.edit.Defined (fun _ => []) s)

theorem scalar_result {c : Frozen} (a : c.Adequate d f p)
    (change : Change p q r.site r.edit) : ScalarResult r p q d f := by
  refine ⟨change.nonidentity,?_⟩
  intro x inside
  have old := (a.point x inside).2
  obtain ⟨new,visits⟩ := change.preserve old.1
  exact ⟨old,completes new,visits⟩

theorem checked {c : Frozen} (ok : checkGraph fuel g = true)
    (roles : Public.scalarReady g selected = true) (accepted : c.validate src g = true)
    (edit : validate r src dst = true) :
    ∃ p q d f, decode src = some p ∧ decode dst = some q ∧
      Public.Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate d f p ∧
      ScalarResult r p q d f := by
  obtain ⟨p,d,f,dec,pub,a⟩ := Public.scalar ok roles accepted
  obtain ⟨_,q,_,_,old,new,change⟩ := validated edit
  cases Option.some.inj (old.symm.trans dec)
  exact ⟨_,_,_,_,dec,new,pub,a,scalar_result a change⟩

def ViewResult (r : Request) (p q : Slice.Image) (c : Slice.Spec) (s : Slice.Meaning) :=
  p.main ≠ q.main ∧ p.leaves = q.leaves ∧
  ∀ xs : Slice.Inputs, xs.map Slice.Arg.ty = c.params → s.safe xs = true →
    ∃ n, Slice.returns p xs n ∧ Slice.returns q xs n ∧ s.post xs n ∧
      Preservation (Slice.step p (Slice.views xs)) (Slice.step q (Slice.views xs))
        (start p.main (Slice.scalars xs)) n
        (fun z => r.edit.Visits r.site z → r.edit.Defined (Slice.views xs) z)

theorem view_result {c : Slice.Spec} {p q : Slice.Image} (a : c.Adequate req s p)
    (change : Change p.main q.main r.site r.edit) (leaves : q.leaves = p.leaves) :
    ViewResult r p q c s := by
  obtain ⟨p,ls⟩ := p
  obtain ⟨q,rs⟩ := q
  change rs = ls at leaves
  subst rs
  refine ⟨change.nonidentity,rfl,?_⟩
  intro xs ty safe
  obtain ⟨n,old,post⟩ := a.point xs ty safe
  obtain ⟨new,visits⟩ := change.preserve_view old.1
  exact ⟨n,old,Slice.completes new,post,visits⟩

theorem checkedView {c : Slice.Spec} (ok : checkGraph fuel g = true)
    (roles : Public.viewReady g selected c = true) (accepted : c.validate req src g = true)
    (edit : validateView r src dst = true) :
    ∃ p q s, Slice.decode src = some p ∧ Slice.decode dst = some q ∧
      Public.View (definitionAt (Graph.statements g)) c s ∧ c.Adequate req s p ∧
      ViewResult r p q c s := by
  obtain ⟨p,s,dec,pub,a⟩ := Public.view ok roles accepted
  obtain ⟨_,q,_,_,old,new,change,same⟩ := validatedView edit
  cases Option.some.inj (old.symm.trans dec)
  exact ⟨_,_,_,dec,new,pub,a,view_result a change same⟩

end Oath.BIR.Opt
