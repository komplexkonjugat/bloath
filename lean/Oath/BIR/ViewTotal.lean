import Oath.BIR.Release

/- A bare @oath on a read-only entry has a consumer-selected domain:
   every represented argument list of the decoded types. This is stronger
   than a conditional result specification for purposes of check removal.
   The proof need not give a closed formula for the answer. -/
namespace Oath.BIR.Slice.Total
open Term Model

def point (b : Body) (f : Term) (zs : Formals) :=
  glob 206 ⋆ legal zs ⋆ glob 106 ⋆ family b f zs

def entry (params : List Ty) (b : Body) (f : Term) :=
  quantify params (point b f (formal params))

def eligible (p : Image) (xs : Inputs) := xs.map Arg.ty = p.main.params ∧ xs.all Arg.valid = true

instance (p : Image) (xs : Inputs) : Decidable (eligible p xs) := by unfold eligible; infer_instance

def validate (r : Request) (bytes : List Nat) (g : Graph) :=
  let m := Graph.statements g
  let i := g.length-1
  (linkRun bytes g i).any fun l =>
    pinned m && l.callee.validate l.image m &&
    g[i]?.any (fun seg => seg.spec.length == 1 && seg.deps.head? == some 2) &&
    decide (l.image.main.name = r.name ∧ l.callee.name = r.leaf ∧ eligible l.image r.witness ∧
      theoremAt m (Graph.start g i) = some (entry l.image.main.params l.body l.callee.code))

structure Adequate (r : Request) (p : Image) : Prop where
  selected : p.main.name = r.name ∧ ∃ c : Callee, c.name = r.leaf ∧ c.Verified p
  all : ∀ xs, eligible p xs → ∃ n, returns p xs n
  admitted : eligible p r.witness ∧ ∃ n, returns p r.witness n

theorem specialize {c : Callee} {xs : Inputs} (l : Pins D) (h : Has D t (entry params b c.code))
    (ty : xs.map Arg.ty = params) : ∃ t', Has D t' (point b c.code (actual xs)) := by
  unfold entry at h
  rw [← ty,← sub_var (quantify _ _)] at h
  obtain ⟨t',σ,p,q,_⟩ := l.specialize xs h
  simp only [point,sub,sub_legal,sub_family,c.closed σ,q] at p
  exact ⟨t',p⟩

theorem checkGraph_adequate (ok : checkGraph fuel g = true) (accept : validate r bytes g = true) :
    ∃ p, decode bytes = some p ∧ Adequate r p := by
  obtain ⟨_,_,E,_,h⟩ := checkGraph_sound _ _ ok
  obtain ⟨p,a,b,d,recovered,good⟩ := linked accept
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨lib,leaf⟩,_⟩,name,callee,live,proof⟩ := good
  have l := pins_of_checked h lib
  obtain ⟨checked,den,calls⟩ := Callee.sound h l leaf
  have every (xs : Inputs) (fits : eligible p xs) : ∃ n, returns p xs n := by
    obtain ⟨_,inst⟩ := specialize l (checked_root h proof) fits.1
    have legal := l.legal xs
    rw [fits.2] at legal
    obtain ⟨_,run,_⟩ := l.loop.terminates l.words.base inst legal
      (family_denotes l den b (uniform_of_recover recovered) xs)
    exact ⟨_,normal recovered calls run⟩
  exact ⟨p,d,⟨name,a,callee,checked⟩,every,live,every _ live⟩

def Preserved (r : Opt.Request) (p q : Image) :=
  p.main ≠ q.main ∧ p.leaves = q.leaves ∧
  ∀ xs, eligible p xs → ∃ n, returns p xs n ∧ returns q xs n ∧
    Opt.Preservation (step p (views xs)) (step q (views xs))
      (start p.main (scalars xs)) n
      (fun z => r.edit.Visits r.site z → r.edit.Defined (views xs) z)

theorem optimized (ok : checkGraph fuel g = true) (accept : validate req src g = true)
    (edit : Opt.validateView r src dst = true) :
    ∃ p q, decode src = some p ∧ decode dst = some q ∧ Adequate req p ∧ Preserved r p q := by
  obtain ⟨p,d,a⟩ := checkGraph_adequate ok accept
  obtain ⟨_,q,_,_,old,new,change,same⟩ := Opt.validatedView edit
  cases Option.some.inj (old.symm.trans d)
  refine ⟨_,_,d,new,a,change.nonidentity,same.symm,?_⟩
  intro xs fits
  obtain ⟨n,done⟩ := a.all xs fits
  cases q with
  | mk q leaves =>
    dsimp at same
    subst leaves
    obtain ⟨after,allVisits⟩ := change.preserve_view done.1
    exact ⟨n,done,completes after,allVisits⟩

open Opt.Release in
theorem bound (ok : checkGraph fuel g = true) (accept : validate req src g = true)
    (edit : Opt.validateView r src dst = true)
    (link : pair annotated view t r src dst before after = true) :
    ∃ a b, view before = some a ∧ view after = some b ∧
      a.target = t.platform ∧ b.target = t.platform ∧
      {r with target := t.platform}.apply a before = some after ∧
      Adequate req a.image ∧ Preserved r a.image b.image := by
  obtain ⟨_,_,old,new,adequate,result⟩ := optimized ok accept edit
  simp only [pair,Bool.and_eq_true] at link
  obtain ⟨⟨⟨_,first⟩,second⟩,wire⟩ := link
  obtain ⟨a,x,u,h⟩ := view_link first old
  obtain ⟨b,y,v,k⟩ := view_link second new
  rw [x] at wire
  exact ⟨a,b,x,y,u,v,of_decide_eq_true wire,h.symm ▸ adequate,by rw [h,k]; exact result⟩

theorem refuse (d : decode bytes = some p) (inside : eligible p xs)
    (bad : Executes p (views xs) (scalars xs) o) (wrong : ∀ n, o ≠ .normal n)
    (ok : checkGraph fuel g = true) : validate r bytes g = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨_,dec,a⟩ := checkGraph_adequate ok accepted
  cases Option.some.inj (dec.symm.trans d)
  obtain ⟨_,done⟩ := a.all xs inside
  exact wrong _ (done.2.2 _ bad)

end Oath.BIR.Slice.Total
