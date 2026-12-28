import Oath.BIR.Generic.ImmutableAdequacy

/- A bare @oath on a read-only entry has a consumer-selected domain:
   every represented argument list of the decoded types. This is stronger
   than a conditional result specification for purposes of check removal.
   The proof need not give a closed formula for the answer. -/
namespace Oath.BIR.Generic.Immutable.Total
open Term Model

def point (b : Body) (f : Term) (zs : Formals) :=
  glob 206 ⋆ legal zs ⋆ glob 106 ⋆ family b f zs

def entry (params : List Ty) (b : Body) (f : Term) :=
  quantify params (point b f (formal params))

def eligible (p : Image) (xs : Inputs) := xs.map Arg.ty = p.main.params ∧ xs.all Arg.valid = true

instance (p : Image) (xs : Inputs) : Decidable (eligible p xs) := by unfold eligible; infer_instance

def validateWith (r : Request) (bytes : List Nat) (g : Graph) (m : Module) :=
  let i := g.length-1
  (linkRun bytes g i).any fun l =>
    pinned m && l.callee.validate m &&
    (V31.nth g i).any (fun seg => seg.spec.length == 1 && seg.deps.head? == some 2) &&
    decide (l.image.main.name = r.name ∧ l.callee.name = r.leaf ∧ eligible l.image r.witness ∧
      rootAt m (Graph.start g i) = some (entry l.image.main.params l.body l.callee.code))

def validate (r : Request) (bytes : List Nat) (g : Graph) :=
  validateWith r bytes g (Graph.statements g)

structure Adequate (r : Request) (p : Image) : Prop where
  selected : p.main.name = r.name ∧ ∃ c : Callee, c.name = r.leaf ∧ c.Verified p
  all : ∀ xs, eligible p xs → ∃ n, returns p xs n
  admitted : eligible p r.witness ∧ ∃ n, returns p r.witness n

theorem specialize {c : Callee} {xs : Inputs} (checked : Checked m D) (l : Pins D) (h : Has D t (entry params b c.code))
    (ty : xs.map Arg.ty = params) : ∃ t', Has D t' (point b c.code (actual xs)) := by
  unfold entry at h
  rw [← ty,← sub_var (quantify _ _)] at h
  obtain ⟨t',σ,p,q,_⟩ := l.specialize checked xs h
  simp only [point,sub,sub_legal,sub_family,c.closed σ,q] at p
  exact ⟨t',p⟩

theorem adequate (h : Checked m D) (accept : validateWith r bytes g m = true) :
    ∃ p, decode bytes = some p ∧ Adequate r p := by
  obtain ⟨p,a,b,d,sel,recovered,good⟩ := linked accept
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨lib,leaf⟩,_⟩,name,callee,live,proof⟩ := good
  have l := pins_of_checked h lib
  obtain ⟨checked,den,calls⟩ := Callee.sound h l sel leaf
  have every (xs : Inputs) (fits : eligible p xs) : ∃ n, returns p xs n := by
    obtain ⟨_,inst⟩ := specialize h l (h.root proof) fits.1
    have legal := l.legal xs
    rw [fits.2] at legal
    obtain ⟨_,run,_⟩ := Loops.terminates h l.base l.loop inst legal
      (family_denotes l den b (uniform_of_recover recovered) xs)
    exact ⟨_,normal recovered calls fits.1 fits.2 run⟩
  exact ⟨p,d,⟨name,a,callee,checked⟩,every,live,every _ live⟩

theorem refuse (h : Checked m D) (d : decode bytes = some p) (inside : eligible p xs)
    (bad : Reachable p.code (start xs) (.stop z o,w)) (wrong : ∀ n, o ≠ .returned (.word n)) :
    validateWith r bytes g m = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨_,dec,a⟩ := adequate h accepted
  cases Option.some.inj (dec.symm.trans d)
  obtain ⟨_,done⟩ := a.all xs inside
  exact wrong _ (Execution.unique done bad)

end Oath.BIR.Generic.Immutable.Total
