import Oath.BIR.ImmutableReadout
import Oath.BIR.Generic.ImmutableEdits
import Oath.BIR.Rewrite

/- The CLI has the same two edit choices as before. Recover the operands
   and all physical spans from the linked instruction. The release reader
   uses only frame metadata, never a second instruction decoder. -/
namespace Oath.BIR.Opt

def Site.entry (k : Site) : Generic.Site := ⟨0,k.block,k.pc⟩

namespace ReadOnly

def annotation (m : Generic.V31.Module) (p : Generic.Immutable.Image) : Wire.Annotated Generic.Immutable.Image :=
  let symbols := m.refs.filterMap fun
    | .callee d => some [d.a,d.b,d.c,d.d]
    | _ => none
  let frames := m.frames.map fun f =>
    let t := f.fn.tail
    Wire.Region.mk f.fn.id f.range.first f.range.stop [] t.exportName t.exportStart t.exportStop
  let types := (List.range m.types.length).filterMap (Generic.Immutable.typeOf m.types)
  ⟨p,m.target,symbols,types,frames,m.names.map Prod.snd⟩

def annotated (bytes : List Nat) :=
  (Generic.Immutable.source bytes).map fun (m,p) => annotation m p

theorem erase_decode (ok : annotated bytes = some a) : Generic.Immutable.decode bytes = some a.image := by
  obtain ⟨⟨m,p⟩,get,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [Generic.Immutable.decode,get]
  rfl

def choice (i : Generic.Instruction) : Generic.Check → Option Edit
  | .load d s r ⟨32,.slice _⟩ => some (.load d s r i.origin)
  | .arithmetic d ⟨32,false⟩ .add x y => some (.binary d .u32 .add x y i.origin)
  | _ => none

def select (p : Generic.Immutable.Image) (k : Site) : Option (Edit × Generic.Batch.Request) := do
  let i ← Generic.fetch p.code k.entry
  let .guard check .checked := i.action | none
  guard (i.frame = 0)
  let edit ← choice i check
  guard (enabled .library edit)
  return (edit,⟨k.entry,0,check,i.origin,i.fields⟩)

def apply (p : Generic.Immutable.Image) (k : Site) (bytes : List Nat) : Option (List Nat) := do
  let (_,row) ← select p k
  return replace bytes row.check.tags.2 row.fields

end ReadOnly

def validateView (r : Request) (src dst : List Nat) :=
  (ReadOnly.annotated src).any fun a =>
    (ReadOnly.select a.image r.site).any fun (edit,row) =>
      decide (r.profile = .library ∧ r.target = a.target ∧ r.definition = 0 ∧ r.frame = 0 ∧
        r.edit = edit ∧ row.site = r.site.entry ∧ ReadOnly.apply a.image r.site src = some dst) &&
      Generic.Batch.validate [row] src dst &&
      (Generic.Immutable.decode dst).any fun q =>
        decide (q.main = a.image.main ∧ q.leaves = a.image.leaves)

theorem validatedView (h : validateView r src dst = true) :
    ∃ a q row, ReadOnly.annotated src = some a ∧ ReadOnly.select a.image r.site = some (r.edit,row) ∧
      ReadOnly.apply a.image r.site src = some dst ∧ Generic.Immutable.decode src = some a.image ∧
      Generic.Immutable.decode dst = some q ∧ Generic.Immutable.Change a.image q r.site.entry ∧
      ∃ v, Generic.V31.decode src = some v ∧ Generic.Batch.Exact v [row] src dst := by
  obtain ⟨a,atSrc,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨⟨edit,row⟩,sel,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨request,batch⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨q,atDst,shape⟩ := (Option.any_eq_true ..).mp right
  obtain ⟨_,_,_,_,eq,site,literal⟩ := of_decide_eq_true request
  obtain ⟨main,leaves⟩ := of_decide_eq_true shape
  have old := ReadOnly.erase_decode atSrc
  obtain ⟨change,actual⟩ := Generic.Immutable.batch_change old atDst main leaves batch
  rw [site] at change
  exact ⟨a,q,row,atSrc,by rw [eq]; exact sel,literal,old,atDst,change,actual⟩

theorem changedView (h : validateView r src dst = true) : src ≠ dst := by
  rintro rfl
  obtain ⟨_,_,_,_,_,_,a,b,c,_⟩ := validatedView h
  exact c.different (congrArg Generic.Immutable.Image.code (Option.some.inj (a.symm.trans b)))

def ViewResult (r : Request) (p q : Generic.Immutable.Image) (c : Generic.Immutable.Spec)
    (s : Generic.Immutable.Meaning) :=
  Generic.Immutable.Change p q r.site.entry ∧
  ∀ xs : Generic.Immutable.Inputs, xs.map Generic.Immutable.Arg.ty = c.params → s.safe xs = true →
    ∃ n, Generic.Immutable.returns p xs n ∧ Generic.Immutable.returns q xs n ∧ s.post xs n ∧
      Generic.Safe p.code [r.site.entry] (Generic.Immutable.start xs) ∧
      Generic.Equivalent p.code q.code (Generic.Immutable.start xs)

theorem view_result {c : Generic.Immutable.Spec} (a : c.Adequate req s p)
    (change : Generic.Immutable.Change p q r.site.entry) : ViewResult r p q c s := by
  refine ⟨change,?_⟩
  intro xs ty safe
  obtain ⟨n,old,post⟩ := a.point xs ty safe
  obtain ⟨new,visits⟩ := change.preserve old
  exact ⟨n,old,new,post,visits⟩

theorem checkedView {c : Generic.Immutable.Spec} (ok : checkGraph fuel g = true)
    (roles : Public.viewReady g selected c = true) (accepted : c.validate req src g = true)
    (edit : validateView r src dst = true) :
    ∃ p q s, Generic.Immutable.decode src = some p ∧ Generic.Immutable.decode dst = some q ∧
      Public.View (definitionAt (Graph.statements g)) c s ∧ c.Adequate req s p ∧
      ViewResult r p q c s := by
  obtain ⟨p,s,dec,pub,a⟩ := Public.view ok roles accepted
  obtain ⟨_,_,_,_,_,_,old,new,change,_⟩ := validatedView edit
  cases Option.some.inj (old.symm.trans dec)
  exact ⟨_,_,_,dec,new,pub,a,view_result a change⟩

end Oath.BIR.Opt
