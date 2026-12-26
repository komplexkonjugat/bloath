import Oath.BIR.Rewrite

/- Correspondence with a strict, single-export Library link. Keep this
   separate from permission to call it, compiler acceptance and lowering
   to an executable. A solved local unit is not a linked envelope. -/
namespace Oath.BIR.Opt.Release
open Wire

structure Target where
  verification : List Nat
  platform : List Nat
  symbol : List Nat
  deriving DecidableEq, Repr

def scalar := exactRead (scalarEnvelope true)
def view := exactRead (Slice.libraryEnvelope true)

-- Everything from the start of the function to the export field
-- (including origin annotations and ownership), then the entire tail.
-- The parser checks minimal lengths and both export representations.
def frameKey (src : List Nat) (f : Region) :=
  (f.id, (src.drop f.first).take (f.exportStart-f.first),
         (src.drop f.exportStop).take (f.stop-f.exportStop))

def link [DecidableEq α] (t : Target) (src dst : List Nat) (a b : Annotated α) :=
  decide (a.target = t.verification ∧ b.target = t.platform ∧
    a.frames.filterMap Region.exported ∈ [[],[t.symbol]] ∧
    b.frames.filterMap Region.exported = [t.symbol] ∧
    a.symbols = b.symbols ∧ a.names = b.names ∧ a.types = b.types ∧
    a.frames.map (frameKey src) = b.frames.map (frameKey dst) ∧ a.image = b.image)

def corresponds [DecidableEq α] (reader release : List Nat → Option (Annotated α))
    (t : Target) (src dst : List Nat) :=
  (reader src).any fun a => (release dst).any fun b => link t src dst a b

theorem same [DecidableEq α] {reader release : List Nat → Option (Annotated α)}
    (ok : corresponds reader release t src dst = true) :
    ∃ a b, reader src = some a ∧ release dst = some b ∧
      a.target = t.verification ∧ b.target = t.platform ∧
      b.frames.filterMap Region.exported = [t.symbol] ∧
      a.frames.map (frameKey src) = b.frames.map (frameKey dst) ∧ a.image = b.image := by
  obtain ⟨a,hs,h⟩ := Slice.any_ok ok
  obtain ⟨b,hd,k⟩ := Slice.any_ok h
  obtain ⟨u,v,_,w,_,_,_,z,e⟩ := of_decide_eq_true k
  exact ⟨a,b,hs,hd,u,v,w,z,e⟩

theorem scalar_link (ok : corresponds annotated scalar t src dst = true)
    (accepted : decode src = some p) :
    ∃ a, scalar dst = some a ∧ a.target = t.platform ∧ a.image = p := by
  obtain ⟨a,b,h,k,_,v,_,_,eq⟩ := same ok
  rw [← erase_decode,h] at accepted
  exact ⟨b,k,v,eq.symm.trans (Option.some.inj accepted)⟩

theorem view_link (ok : corresponds Slice.annotated view t src dst = true)
    (accepted : Slice.decode src = some p) :
    ∃ a, view dst = some a ∧ a.target = t.platform ∧ a.image = p := by
  obtain ⟨a,b,h,k,_,v,_,_,eq⟩ := same ok
  rw [← Slice.erase_decode,h] at accepted
  exact ⟨b,k,v,eq.symm.trans (Option.some.inj accepted)⟩

-- Compare both links. Reconstruct the second edit with offsets from
-- the *release* frame. Neither export nor platform is a wildcard.
def pair [DecidableEq α] (reader release : List Nat → Option (Annotated α))
    (t : Target) (r : Request) (src dst before after : List Nat) :=
  r.target == t.verification && corresponds reader release t src before &&
    corresponds reader release t dst after &&
    (release before).any fun a => decide ({r with target := t.platform}.apply a before = some after)

-- A fresh dispatch, a changed fallback and missing helper frames are all
-- changes to this particular input. V1 admits exactly one byte string.
theorem exact_candidate [DecidableEq α] {reader release : List Nat → Option (Annotated α)}
    (ok : pair reader release t r src dst before after = true)
    (different : other ≠ after) :
    pair reader release t r src dst before other = false := by
  apply Bool.eq_false_iff.mpr
  intro also
  obtain ⟨a,h,w⟩ := Slice.any_ok (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨b,h',w'⟩ := Slice.any_ok (Bool.and_eq_true_iff.mp also).2
  cases Option.some.inj (h.symm.trans h')
  exact different (Option.some.inj ((of_decide_eq_true w').symm.trans (of_decide_eq_true w)))

theorem bound_scalar {c : Frozen} (ok : checkGraph fuel g = true)
    (roles : Public.scalarReady g selected = true) (accepted : c.validate src g = true)
    (edit : validate r src dst = true)
    (bound : pair annotated scalar t r src dst before after = true) :
    ∃ a b d f, scalar before = some a ∧ scalar after = some b ∧
      a.target = t.platform ∧ b.target = t.platform ∧
      {r with target := t.platform}.apply a before = some after ∧
      Public.Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate d f a.image ∧
      ScalarResult r a.image b.image d f := by
  obtain ⟨_,_,_,_,old,new,pub,adequate,result⟩ := checked ok roles accepted edit
  simp only [pair,Bool.and_eq_true] at bound
  obtain ⟨⟨⟨_,first⟩,second⟩,wire⟩ := bound
  obtain ⟨a,x,u,h⟩ := scalar_link first old
  obtain ⟨b,y,v,k⟩ := scalar_link second new
  rw [x] at wire
  exact ⟨a,b,_,_,x,y,u,v,of_decide_eq_true wire,pub,h.symm ▸ adequate,by rw [h,k]; exact result⟩

theorem bound_view {c : Slice.Spec} (ok : checkGraph fuel g = true)
    (roles : Public.viewReady g selected c = true) (accepted : c.validate req src g = true)
    (edit : validateView r src dst = true)
    (bound : pair Slice.annotated view t r src dst before after = true) :
    ∃ a b s, view before = some a ∧ view after = some b ∧
      a.target = t.platform ∧ b.target = t.platform ∧
      {r with target := t.platform}.apply a before = some after ∧
      Public.View (definitionAt (Graph.statements g)) c s ∧ c.Adequate req s a.image ∧
      ViewResult r a.image b.image c s := by
  obtain ⟨_,_,_,old,new,pub,adequate,result⟩ := checkedView ok roles accepted edit
  simp only [pair,Bool.and_eq_true] at bound
  obtain ⟨⟨⟨_,first⟩,second⟩,wire⟩ := bound
  obtain ⟨a,x,u,h⟩ := view_link first old
  obtain ⟨b,y,v,k⟩ := view_link second new
  rw [x] at wire
  exact ⟨a,b,_,x,y,u,v,of_decide_eq_true wire,pub,h.symm ▸ adequate,by rw [h,k]; exact result⟩

-- The caller set is an independent premise. An unchecked assertion about
-- a guard, a fallback or a set of incoming edges cannot supply this proof.
def Covers {α : Type} (entry : α → Prop) (safe : α → Bool) := ∀ x, entry x → safe x = true

theorem direct (result : ScalarResult r p q d f) (covered : Covers entry d) (actual : entry x) :
    Completes p .frozen (inputs x 0) (.normal (f x)) ∧
    Completes q .frozen (inputs x 0) (.normal (f x)) :=
  ⟨(result.2 x (covered x actual)).1,(result.2 x (covered x actual)).2.1⟩

theorem direct_view (result : ViewResult r p q c s) (covered : Covers entry s.safe)
    (actual : entry xs) (ty : xs.map Slice.Arg.ty = c.params) :
    ∃ n, Slice.returns p xs n ∧ Slice.returns q xs n ∧ s.post xs n := by
  obtain ⟨n,h,k,z,_⟩ := result.2.2 xs ty (covered xs actual)
  exact ⟨n,h,k,z⟩

theorem uncovered (actual : entry x) (bad : safe x = false) : ¬ Covers entry safe :=
  fun h => Bool.noConfusion (bad.symm.trans (h x actual))

theorem gap_excludes (result : ScalarResult r p q d f)
    (gap : Executes q .frozen (inputs x 0) (.proofGap site)) : d x = false := by
  apply Bool.eq_false_iff.mpr
  intro inside
  have wrong := (result.2 x inside).2.1.2.2 _ gap
  contradiction

theorem view_gap_excludes (result : ViewResult r p q c s)
    (ty : xs.map Slice.Arg.ty = c.params)
    (gap : Slice.Executes q (Slice.views xs) (Slice.scalars xs) (.proofGap site)) :
    s.safe xs = false := by
  apply Bool.eq_false_iff.mpr
  intro inside
  obtain ⟨_,_,fin,_⟩ := result.2.2 xs ty inside
  have wrong := fin.2.2 _ gap
  contradiction

end Oath.BIR.Opt.Release
