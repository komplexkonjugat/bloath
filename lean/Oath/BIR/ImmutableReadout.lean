import Oath.BIR.Support
import Oath.BIR.ImmutableRoots

/- Read the four observations at the exact mixed telescope. A constructor
   quotation has no globals. Converting the compact quoted arguments of a
   checked entry to these terms uses the independently pinned word library. -/
namespace Oath.BIR.Public
open Term Model Generic.Immutable

def viewRoles (c : Spec) : Roles :=
  [(c.domain,quantify c.params B),(c.limit,quantify c.params N),
   (c.condition,quantify c.params B),(c.reference,quantify c.params N)]

def viewReady (g : Graph) (atSlots : List Occurrence) (c : Spec) :=
  selectedAt g atSlots (viewRoles c) && ready (Graph.statements g) (viewRoles c)

def quoteArg : Arg → Term
  | .u32 n | .u64 n => numeral n
  | .view _ xs => quoteList xs

def applied (f : Term) (xs : Inputs) := xs.foldl (fun g a => g ⋆ quoteArg a) f

private theorem applied_uses (xs : Inputs) (h : Uses u f) : Uses u (applied f xs) := by
  induction xs generalizing f with
  | nil => exact h
  | cons a xs ih =>
    apply ih (f := f ⋆ quoteArg a)
    refine ⟨h,?_⟩
    cases a with
    | u32 | u64 => exact uses_number _ _
    | view _ vs =>
      induction vs with
      | nil => exact ⟨trivial,trivial⟩
      | cons x _ tail => exact ⟨⟨⟨trivial,trivial⟩,uses_number _ x⟩,tail⟩

private theorem applied_compact (p : Pins D) (xs : Inputs) (h : Conv D f g) :
    Conv D (applyAll f (actual xs)) (applied g xs) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons a xs ih =>
    apply ih (f := f ⋆ a.code) (g := g ⋆ quoteArg a)
    apply h.app
    cases a with
    | u32 | u64 => exact p.number _
    | view => exact p.sequence _

private theorem telescope_closed (ts : List Ty) (cl : Closed A) : Closed (quantify ts A) := by
  intro σ
  induction ts generalizing σ with
  | nil => exact cl _
  | cons t ts ih =>
    change sub σ (inputType t ⇒' quantify ts A) = _
    rw [sub,ih,show sub σ (inputType t) = inputType t by cases t <;> rfl]
    rfl

private theorem applied_has (xs : Inputs) (cl : Closed A)
    (h : Has D f (quantify (xs.map Arg.ty) A)) : Has D (applied f xs) A := by
  induction xs generalizing f with
  | nil => exact h
  | cons a xs ih =>
    change Has D f (inputType a.ty ⇒' quantify (xs.map Arg.ty) A) at h
    have arg : Has D (quoteArg a) (inputType a.ty) := by
      cases a with
      | u32 | u64 => exact numeral_has _ _
      | view => exact quote_has _ _
    have t := h.applyPi arg
    rw [inst,telescope_closed _ cl] at t
    exact ih t

def View (D : Defs) (c : Spec) (s : Meaning) :=
  ∀ xs : Inputs, xs.map Arg.ty = c.params →
    Truth D (applied (glob c.domain) xs) (s.domain xs) ∧
    Denotes D (applied (glob c.limit) xs) (s.limit xs) ∧
    Truth D (applied (glob c.condition) xs) (s.condition xs) ∧
    Denotes D (applied (glob c.reference) xs) (s.reference xs)

theorem View.unique (a : View D c s) (b : View D c t) (ty : xs.map Arg.ty = c.params) :
    s.domain xs = t.domain xs ∧ s.limit xs = t.limit xs ∧
    s.condition xs = t.condition xs ∧ s.reference xs = t.reference xs := by
  obtain ⟨d,l,e,r⟩ := a xs ty
  obtain ⟨d',l',e',r'⟩ := b xs ty
  exact ⟨boolean_injective (d.symm.trans d'),numeral_injective (l.symm.trans l'),
    boolean_injective (e.symm.trans e'),numeral_injective (r.symm.trans r')⟩

theorem view_read {c : Spec} (h : Derives [] m ps E) (ok : accepts m u (viewRoles c) = true) :
    ∃ s, ∀ {D}, Realizes u (interpretation E) D → View D c s := by
  simp only [accepts,viewRoles,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ok
  obtain ⟨_,d,l,e,r⟩ := ok
  let D := interpretation E
  let v := h.valid .start
  let point (xs : Inputs) : {y : Bool × Nat × Bool × Nat // xs.map Arg.ty = c.params →
      Truth D (applied (glob c.domain) xs) y.1 ∧ Denotes D (applied (glob c.limit) xs) y.2.1 ∧
      Truth D (applied (glob c.condition) xs) y.2.2.1 ∧ Denotes D (applied (glob c.reference) xs) y.2.2.2} := by
    if ty : xs.map Arg.ty = c.params then
      have atRole {i A} (rule : role m u i (quantify c.params A) = true) (cl : Closed A) :=
        applied_has (D := D) (f := glob i) xs cl (by rw [ty]; exact has_role h rule)
      obtain ⟨b,hb⟩ := Development.truth v (atRole d (fun _ => rfl)).bit
      obtain ⟨n,hn⟩ := Development.value v (atRole l (fun _ => rfl)).number
      obtain ⟨q,hq⟩ := Development.truth v (atRole e (fun _ => rfl)).bit
      obtain ⟨x,hx⟩ := Development.value v (atRole r (fun _ => rfl)).number
      exact ⟨(b,n,q,x),fun _ => ⟨hb,hn,hq,hx⟩⟩
    else exact ⟨default,fun h => False.elim (ty h)⟩
  let y xs := (point xs).val
  refine ⟨⟨fun xs => (y xs).1,fun xs => (y xs).2.1,fun xs => (y xs).2.2.1,fun xs => (y xs).2.2.2⟩,?_⟩
  intro F model xs ty
  obtain ⟨a,b,q,z⟩ := (point xs).property ty
  have use {i t} (ok : role m u i t = true) : Uses u (applied (glob i) xs) :=
    applied_uses xs (Bool.and_eq_true_iff.mp ok).1
  exact ⟨model.transport (use d) (uses_bit _ _) a,model.transport (use l) (uses_number _ _) b,
    model.transport (use e) (uses_bit _ _) q,model.transport (use r) (uses_number _ _) z⟩

-- Only add equations recovered at these same global addresses. The
-- consumer's original list may be sparse, and is still checked verbatim.
def extra (m : Module) (u : Mask) :=
  (List.range u.size).filterMap fun i =>
    if marked u i then (definitionAt m i).map (i,·) else none

def enrich (m : Module) (u : Mask) (c : Spec) : Spec :=
  { c with definitions := c.definitions ++ extra m u }

theorem enrich_pinned (c : Spec) (m : Module) (u : Mask) :
    (enrich m u c).pinned m = c.pinned m := by
  have all : (extra m u).all (fun d => decide (definitionAt m d.1 = some d.2)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,_,get⟩ := List.mem_filterMap.mp hx
    split at get
    · obtain ⟨b,eq,rfl⟩ := Option.map_eq_some_iff.mp get
      exact decide_eq_true eq
    · contradiction
  simp only [Spec.pinned,enrich,List.all_append,bodyAt_eq,all,Bool.and_true]

theorem synthesize {c : Spec} (h : Derives [] m ps E) (ok : accepts m u (viewRoles c) = true) :
    ∃ s, View (definitionAt m) c s ∧ (enrich m u c).Interprets s := by
  obtain ⟨s,read⟩ := view_read h ok
  have cov := (Bool.and_eq_true_iff.mp ok).1
  refine ⟨s,read (statement h cov),⟨?_⟩⟩
  intro D pins eq xs ty
  have model : Realizes u (interpretation E) D := by
    refine checked_equations h cov ?_
    intro i b mem get _
    apply Red.conv
    apply eq (i,b)
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    have lt : i < u.size := by
      apply Nat.lt_of_not_ge
      intro bad
      simp [marked,Array.getElem?_eq_none bad] at mem
    exact ⟨i,List.mem_range.mpr lt,by simp [mem,get]⟩
  obtain ⟨a,b,q,z⟩ := read model xs ty
  exact ⟨(applied_compact pins xs (.refl _)).trans a,(applied_compact pins xs (.refl _)).trans b,
    (applied_compact pins xs (.refl _)).trans q,(applied_compact pins xs (.refl _)).trans z⟩

private theorem forget {c : Spec} (a : (enrich m u c).Adequate req s p) :
    c.Adequate req s p := ⟨a.signature,a.point,a.admitted⟩

theorem view {c : Spec} (ok : checkGraph fuel g = true) (selected : viewReady g roles c = true)
    (accepted : c.validate req bytes g = true) :
    ∃ p s, Generic.Immutable.decode bytes = some p ∧ View (definitionAt (Graph.statements g)) c s ∧
      c.Adequate req s p := by
  obtain ⟨_,_,_,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨s,read,spec⟩ := synthesize (c := c) h (Bool.and_eq_true_iff.mp selected).2
  have valid : (enrich (Graph.statements g) (hull (Graph.statements g) (viewRoles c)) c).validate
      req bytes g = true := by
    unfold Spec.validate Spec.validateWith
    simp only [enrich_pinned]
    exact accepted
  obtain ⟨p,dec,a⟩ := checked_immutable spec ok valid
  exact ⟨p,s,dec,read,forget a⟩

theorem viewPair {c : Spec} (ok : checkGraph fuel g = true) (selected : viewReady g roles c = true)
    (accepted : c.validateSwap a b left right g = true) :
    ∃ p q s, Generic.Immutable.decode left = some p ∧ Generic.Immutable.decode right = some q ∧
      View (definitionAt (Graph.statements g)) c s ∧ c.Swap a b s p q := by
  obtain ⟨_,_,_,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨s,read,spec⟩ := synthesize (c := c) h (Bool.and_eq_true_iff.mp selected).2
  have valid : (enrich (Graph.statements g) (hull (Graph.statements g) (viewRoles c)) c).validateSwap
      a b left right g = true := by
    unfold Spec.validateSwap Spec.swapWith
    simp only [enrich_pinned]
    exact accepted
  obtain ⟨p,q,d,e,swap⟩ := checked_immutable_pair spec ok valid
  exact ⟨p,q,s,d,e,read,swap.sameCaller,forget swap.left,forget swap.right,swap.substitute⟩

end Oath.BIR.Public
