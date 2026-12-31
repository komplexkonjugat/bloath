import Oath.BIR.Development

/- A public observation may not depend on opaque witnesses, even through
   an unused node. Discover a finite set of slots in one descending pass
   over the relocated declarations. Check the result independently. -/
namespace Oath.BIR.Public
open Term Model
set_option backward.match.sparseCases false

abbrev Mask := Array Bool
abbrev Roles := List (Nat × Term)
def marked (u : Mask) (i : Nat) := u[i]?.getD false

private def follow (u : Mask) : Node → Mask
  | .glob j => u.setIfInBounds j true
  | _ => u

def hull (m : Module) (roles : Roles) : Mask := Id.run do
  let ds := m.toArray
  let mut u := roles.foldl (fun u r => u.setIfInBounds r.1 true) (Array.replicate ds.size false)
  for k in List.range ds.size do
    let i := ds.size - 1 - k
    if marked u i then
      let some d := ds[i]? | continue
      u := d.statement.foldl follow u
      if let some body := d.definition then u := body.foldl follow u
  return u

def raw (u : Mask) (i : Nat) (ns : Terms) := ns.all fun
  | .glob j => decide (j < i) && marked u j
  | _ => true

def covers (m : Module) (u : Mask) :=
  let ds := m.toArray
  u.size == ds.size && (List.range u.size).all fun i =>
    !marked u i || ds[i]?.any fun d =>
      raw u i d.statement && d.definition.any (raw u i)

def role (m : Module) (u : Mask) (i : Nat) (A : Term) :=
  marked u i && decide (((Wire.itemAt m i).bind fun d => table i d.statement) = some A)

def accepts (m : Module) (u : Mask) (roles : Roles) :=
  covers m u && roles.all (fun r => role m u r.1 r.2)

def ready (m : Module) (roles : Roles) := accepts m (hull m roles) roles

-- A role is an occurrence in the selected graph. Preserve the order and
-- multiplicity of the consumer's choices, even for equal definitions.
structure Occurrence where
  segment : Nat
  localSlot : Nat
  name : String
  deriving DecidableEq, Repr

def Occurrence.matches (g : Graph) (r : Occurrence) (i : Nat) :=
  i == Graph.start g r.segment + r.localSlot &&
    (Wire.itemAt g r.segment).any fun s =>
      (Wire.itemAt s.spec r.localSlot).any fun d => decide (d.name = r.name)

def selectedAt (g : Graph) (selected : List Occurrence) (roles : Roles) :=
  selected.length == roles.length && (selected.zip roles).all fun (r,k) => r.matches g k.1

def Uses (u : Mask) : Term → Prop
  | .glob i => marked u i = true
  | .app a b | .lam a b | .pi a b => Uses u a ∧ Uses u b
  | _ => True

private theorem expand_uses {a : Array Term} {n : Node}
    (prior : ∀ t ∈ a, Uses u t) (h : ∀ j, n = .glob j → marked u j = true)
    (ok : expand i a n = some t) : Uses u t := by
  have elem {k : Nat} {b : Term} (e : a[k]? = some b) :=
    prior b (Array.mem_of_getElem? e)
  cases n with
  | var | univ | glob =>
    simp only [expand] at ok
    split at ok
    · cases ok
      first | exact h _ rfl | trivial
    · contradiction
  | con => cases ok; trivial
  | app i j | pi i j | lam i j =>
    cases x : a[i]? <;> cases y : a[j]? <;> simp only [expand,x,y] at ok <;> cases ok
    exact ⟨elem x,elem y⟩

private theorem fold_uses {ns : Terms} {a b : Array Term}
    (prior : ∀ t ∈ a, Uses u t) (h : raw u i ns = true)
    (ok : ns.foldlM (fun acc n => acc.push <$> expand i acc n) a = some b) :
    ∀ t ∈ b, Uses u t := by
  induction ns generalizing a with
  | nil => cases ok; exact prior
  | cons n ns ih =>
    simp only [raw,List.all_cons,Bool.and_eq_true] at h
    rw [List.foldlM_cons] at ok
    cases e : expand i a n with
    | none => rw [e] at ok; contradiction
    | some v =>
      rw [e] at ok
      apply ih (a := a.push v) _ h.2 ok
      intro t ht
      rcases Array.mem_push.mp ht with old | rfl
      · exact prior t old
      · exact expand_uses prior (by rintro j rfl; exact (Bool.and_eq_true_iff.mp h.1).2) e

theorem table_uses (h : raw u i ns = true) (ok : table i ns = some t) : Uses u t := by
  unfold table at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,a,fold,last⟩ := ok
  apply fold_uses (a := #[]) (by simp) h fold
  exact Array.mem_of_getElem? (i := a.size - 1) last

theorem covered (ok : covers m u = true) (mark : marked u i = true) :
    ∃ d body, Wire.itemAt m i = some d ∧ d.definition = some body ∧
      raw u i d.statement = true ∧ raw u i body = true := by
  have lt : i < u.size := by
    apply Nat.lt_of_not_ge
    intro bad
    simp [marked,Array.getElem?_eq_none bad] at mark
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr lt)
  simp only [mark,Bool.not_true,Bool.false_or,← Index.array] at test
  cases e : Wire.itemAt m i with
  | none => rw [e] at test; contradiction
  | some d =>
    rw [e] at test
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    cases f : d.definition with
    | none => rw [f] at b; contradiction
    | some body => rw [f] at b; exact ⟨d,body,rfl,f,a,b⟩

theorem has_role (h : Derives [] m ps E) (ok : role m u i A = true) :
    Has (interpretation E) (glob i) A := by
  obtain ⟨_,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨d,get,val⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true r)
  obtain ⟨b,e,_,ty,_⟩ := h.binding get
  simp only [List.length_nil,Nat.zero_add] at e ty
  cases Option.some.inj (ty.symm.trans val)
  exact sound (h.valid .start) (.glob e ((h.valid .start).closed e).1)

-- Preserve conversion over the chosen slots. The target need only
-- implement the equations; its definitions need not be syntactic copies.
def Realizes (u : Mask) (D F : Defs) :=
  ∀ ⦃i b⦄, marked u i = true → D i = some b → Closed b → Uses u b ∧ Conv F (glob i) b

variable {D F : Defs}

theorem checked_equations (h : Derives [] m ps E) (ok : covers m u = true)
    (eq : ∀ i b, marked u i = true → definitionAt m i = some b → Closed b → Conv F (glob i) b) :
    Realizes u (interpretation E) F := by
  intro i b hi get cl
  obtain ⟨d,body,atSlot,defn,_,rawBody⟩ := covered ok hi
  obtain ⟨v,e,_,_,value⟩ := h.binding atSlot
  have t := value body defn
  simp only [List.length_nil,Nat.zero_add] at e t
  simp only [interpretation,e,Option.map_some,Option.some.injEq] at get
  subst b
  exact ⟨table_uses rawBody t,eq _ _ hi (by simp [definitionAt,atSlot,defn,t]) cl⟩

theorem statement (h : Derives [] m ps E) (ok : covers m u = true) :
    Realizes u (interpretation E) (definitionAt m) :=
  checked_equations h ok fun _ _ _ e cl => .ofPar (.delta e cl)

theorem Uses.rename (a : Uses u t) (ρ : Nat → Nat) : Uses u (Term.rename ρ t) := by
  induction t generalizing ρ with
  | app _ _ x y => exact ⟨x a.1 _,y a.2 _⟩
  | lam _ _ x y | pi _ _ x y => exact ⟨x a.1 _,y a.2 _⟩
  | _ => exact a

theorem Uses.sub (a : Uses u t) (args : ∀ i, Uses u (σ i)) : Uses u (Term.sub σ t) := by
  have lift {τ} (h : ∀ i, Uses u (τ i)) : ∀ i, Uses u (up τ i) := by
    intro i
    cases i with
    | zero => trivial
    | succ i => exact (h i).rename _
  induction t generalizing σ with
  | var => apply args
  | app _ _ x y => exact ⟨x a.1 args,y a.2 args⟩
  | lam _ _ x y | pi _ _ x y => exact ⟨x a.1 args,y a.2 (lift args)⟩
  | _ => exact a

theorem Uses.root (r : Root f a b) (x : Uses u f) (y : Uses u a) : Uses u b := by
  cases r with
  | beta =>
    apply Uses.sub x.2
    intro i
    cases i with | zero => exact y | succ => trivial
  | nz | bt | bt1 | lz | lz1 => exact x.1.2
  | ns => exact ⟨⟨x.2,y.2⟩,x,y.2⟩
  | vz => exact x.1.1.2
  | vs => exact ⟨⟨⟨⟨x.1.2,y.1.1.2⟩,y.1.2⟩,y.2⟩,⟨x.1,y.1.1.2⟩,y.2⟩
  | j => exact x.1.2
  | fst => exact y.1.2
  | snd => exact y.2
  | bf | bf1 => exact x.2
  | ls | ls1 => exact ⟨⟨⟨x.2,y.1.2⟩,y.2⟩,x,y.2⟩

theorem Realizes.step (model : Realizes u D F) (s : Par D a b) (ok : Uses u a) :
    Uses u b ∧ Conv F a b := by
  induction s with
  | delta e cl => exact model ok e cl
  | app _ _ x y => exact ⟨⟨(x ok.1).1,(y ok.2).1⟩,(x ok.1).2.app (y ok.2).2⟩
  | lam _ _ x y => exact ⟨⟨(x ok.1).1,(y ok.2).1⟩,(x ok.1).2.lam (y ok.2).2⟩
  | pi _ _ x y => exact ⟨⟨(x ok.1).1,(y ok.2).1⟩,(x ok.1).2.pi (y ok.2).2⟩
  | contract _ _ _ r x y =>
    exact ⟨Uses.root r (x ok.1).1 (y ok.2).1,((x ok.1).2.app (y ok.2).2).trans (.root r)⟩
  | _ => exact ⟨ok,.refl _⟩

theorem Realizes.steps (model : Realizes u D F) (s : Red D a b) (ok : Uses u a) :
    Uses u b ∧ Conv F a b := by
  induction s with
  | refl => exact ⟨ok,.refl _⟩
  | step _ p ih =>
    have next := model.step p ih.1
    exact ⟨next.1,ih.2.trans next.2⟩

theorem Realizes.transport (model : Realizes u D F) (a : Uses u x) (b : Uses u y)
    (h : Conv D x y) : Conv F x y := by
  obtain ⟨_,l,r⟩ := h
  exact (model.steps l a).2.trans (model.steps r b).2.symm

theorem uses_number (u : Mask) (n : Nat) : Uses u (numeral n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ⟨trivial,ih⟩

theorem uses_bit (u : Mask) (b : Bool) : Uses u (boolean b) := by cases b <;> trivial

end Oath.BIR.Public
