import Oath.BIR.Generic.LoopWalk
import Oath.BIR.Generic.LoopValues

/- Quote the simultaneous snapshot in the old environment. Entering
   the body binds the new product and its predecessor continuation.
   The original fuel and every enclosing continuation move under both
   binders, including for a sequential loop reached on an exit. -/
namespace Oath.BIR.Generic.Loops
open Scalar Term
set_option backward.match.sparseCases false

def Item.code (enc : Encoding) (ρ : Vars) (φ : Bindings) : Item → Term
  | .num _ a => a.code enc ρ φ
  | .bit c => c.code enc ρ φ
  | .bytes _ a => a.code enc ρ φ
  | .flags n => (inputWords 0 n).code enc ρ φ

def tuple (enc : Encoding) (ρ : Vars) (φ : Bindings) : Transfer → Term
  | [] => Z
  | (_,v)::xs => if xs.isEmpty then v.code enc ρ φ else
      mkPair (Loop.sortOf v.kind.field) (Loop.stateTy (fields (schema xs)))
        (v.code enc ρ φ) (tuple enc ρ φ xs)

theorem Item.sub_code (v : Item) :
    sub σ (v.code enc ρ φ) = v.code enc (fun i => sub σ (ρ i)) (substBindings σ φ) := by
  cases v <;> simp only [code,Word.sub_code,Cond.sub_code,Bytes.sub_code]

theorem sub_tuple (xs : Transfer) :
    sub σ (tuple enc ρ φ xs) = tuple enc (fun i => sub σ (ρ i)) (substBindings σ φ) xs := by
  induction xs with
  | nil => rfl
  | cons field xs ih =>
    obtain ⟨_,v⟩ := field
    rw [tuple,tuple]
    split <;> simp only [mkPair,sub,Loop.sub_sort,Loop.sub_stateTy,Item.sub_code,ih]

variable {D : Defs} {enc : Encoding} {ρ : Vars} {x : Inputs} {s : BIR.Values}

private theorem component (L : Library D) (support : Support D enc)
    (input : ∀ i, Denotes D (ρ i) (x i)) (read : Reads D φ s)
    (v : Item) (eq : Conv D z (v.code enc ρ φ)) :
    ReadsAt D (Loop.single v.kind.field z) (v.value x s) := by
  cases v with
  | num _ a => exact ⟨eq.trans (a.denotes L support input read),.refl _,fun _ => .root .beta⟩
  | bit c => exact ⟨.refl _,eq.trans (c.denotes L support input read),fun _ => .root .beta⟩
  | bytes _ a =>
    exact ⟨.refl _,.refl _,fun i => (eq.fn _).trans (a.denotes L support input read i)⟩
  | flags n =>
    exact ⟨.refl _,.refl _,fun i => (eq.fn _).trans ((inputWords 0 n).denotes L support input read i)⟩

theorem tuple_reads (L : Library D) (support : Support D enc)
    (input : ∀ i, Denotes D (ρ i) (x i)) (read : Reads D φ s)
    (eq : Conv D z (tuple enc ρ φ xs)) :
    Reads D (Loop.bindings (fields (schema xs)) z) (transfer x s xs) := by
  induction xs generalizing z with
  | nil => exact empty_reads D
  | cons pair xs ih =>
    obtain ⟨i,v⟩ := pair
    intro j
    cases xs with
    | nil =>
      simp only [fields,schema,List.map_cons,List.map_nil,Loop.bindings,transfer,List.isEmpty_nil,ite_true]
      split
      · exact component L support input read v eq
      · exact empty_reads D j
    | cons hd tail =>
      let a := Loop.sortOf v.kind.field
      let b := Loop.stateTy (fields (schema (hd::tail)))
      have left : Conv D (proj .first a b z) (v.code enc ρ φ) := (Conv.arg _ eq).trans (.root .fst)
      have right : Conv D (proj .second a b z) (tuple enc ρ φ (hd::tail)) :=
        (Conv.arg _ eq).trans (.root .snd)
      simp only [fields,schema,List.map_cons,Loop.bindings,transfer,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      split
      · exact component L support input read v left
      · exact ih right j

private def liftTwo (t : Term) := shift 1 (shift 1 t)
private def under (κ : Env Term) (key : Key) :=
  install (fun i => liftTwo (κ i)) key ♯0
private def empty : Env Term := fun key => lam (Loop.stateTy key.2) (glob 97)

def render (mode : Mode) (base : Nat) (enc : Encoding) (ρ : Vars) (k : Term)
    (φ : Bindings) (κ : Env Term) : Path → Term
  | .returned _ v => glob 95 ⋆ Output.code enc ρ φ v
  | .trap _ kind _ entry => if mode = .contract ∧ entry ∧ kind = 4 then glob 96 else glob 97
  | .guard _ c t => glob 99 ⋆ c.code enc ρ φ ⋆ render mode base enc ρ k φ κ t
  | .branch _ c t f =>
    glob 98 ⋆ c.code enc ρ φ ⋆ render mode base enc ρ k φ κ t ⋆ render mode base enc ρ k φ κ f
  | .resume _ e => κ e.key ⋆ tuple enc ρ φ e.state
  | .enter _ e t =>
    let A := Loop.stateTy e.key.2
    let step := lam A (lam (A ⇒' glob 91) (render mode base enc (fun i => liftTwo (ρ i))
      (liftTwo k) (Loop.bindings e.key.2 ♯1) (under κ e.key) t))
    glob (base+1) ⋆ A ⋆ step ⋆ k ⋆ tuple enc ρ φ e.state

def family (mode : Mode) (base : Nat) (enc : Encoding) (ρ : Vars) (t : Path) :=
  lam N (render mode base enc (fun i => shift 1 (ρ i)) ♯0 emptyBindings empty t)

private theorem sub_lift (σ : Vars) (t : Term) :
    sub (up (up σ)) (liftTwo t) = liftTwo (sub σ t) := by
  rw [liftTwo,sub_shift_one,sub_shift_one]; rfl

private theorem sub_under (σ : Vars) (κ : Env Term) (key : Key) :
    (fun i => sub (up (up σ)) (under κ key i)) = under (fun i => sub σ (κ i)) key := by
  funext i
  unfold under install
  split
  · rfl
  · exact sub_lift _ _

theorem sub_render (t : Path) :
    sub σ (render mode base enc ρ k φ κ t) = render mode base enc (fun i => sub σ (ρ i))
      (sub σ k) (substBindings σ φ) (fun key => sub σ (κ key)) t := by
  induction t generalizing σ ρ k φ κ with
  | enter _ e t ih =>
    simp only [render,sub,Loop.sub_stateTy,sub_tuple,ih,Loop.sub_bindings,sub_under,sub_lift]
    rfl
  | trap => simp only [render]; split <;> rfl
  | resume => simp only [render,sub,sub_tuple]
  | _ => simp only [render,sub,Output.sub_code,Cond.sub_code, *]

theorem sub_family (t : Path) :
    sub σ (family mode base enc ρ t) = family mode base enc (fun i => sub σ (ρ i)) t := by
  simp only [family,sub,sub_render,empty,Loop.sub_stateTy,sub_shift_one,N]
  rfl

private theorem undo (z more t : Term) :
    sub (pushMany [more,z]) (liftTwo t) = t := by
  simp only [liftTwo,shift,sub_rename]
  exact sub_var _

private theorem open_under (z more : Term) (κ : Env Term) (key : Key) :
    (fun i => sub (pushMany [more,z]) (under κ key i)) = install κ key more := by
  funext i
  unfold under install
  split
  · rfl
  · exact undo _ _ _

private theorem apply_step (t : Path) (key : Key) (z more : Term) :
    let A := Loop.stateTy key.2
    let step := lam A (lam (A ⇒' glob 91) (render mode base enc (fun i => liftTwo (ρ i))
      (liftTwo k) (Loop.bindings key.2 ♯1) (under κ key) t))
    Conv D (step ⋆ z ⋆ more)
      (render mode base enc ρ k (Loop.bindings key.2 z) (install κ key more) t) := by
  intro A step
  refine (two (Red.refl (a := step)) z more).conv.trans ?_
  rw [sub_render,Loop.sub_bindings,open_under]
  simp only [undo]
  exact .refl _

def Continuation (D : Defs) (fs : Fields) (v : Term) (r : Resume) :=
  ∀ z s, Reads D (Loop.bindings fs z) s → Conv D (v ⋆ z) (r s).pack

def Continues (D : Defs) (κ : Env Term) (env : Env Resume) :=
  ∀ key, Continuation D key.2 (κ key) (env key)

private theorem Continues.push {key : Key} (h : Continues D κ env)
    (a : Continuation D key.2 v more) :
    Continues D (install κ key v) (install env key more) := by
  intro i
  unfold install
  split
  · subst i; exact a
  · exact h i

theorem iterate_denotes (L : Library D) (pins : Loop.Pins D base)
    (fs : Fields) (step : Term) (body : Resume → Resume)
    (act : ∀ more r, Continuation D fs more r →
      ∀ z w, Reads D (Loop.bindings fs z) w → Conv D (step ⋆ z ⋆ more) (body r w).pack)
    (n : Nat) :
    Continuation D fs (glob (base+1) ⋆ Loop.stateTy fs ⋆ step ⋆ numeral n) (iterate body n) := by
  let A := Loop.stateTy fs
  have expand : Conv D (glob (base+1) ⋆ A ⋆ step ⋆ numeral n) (Loop.roll A step n) :=
    (three (pins .visits) A step (numeral n)).conv
  suffices h : Continuation D fs (Loop.roll A step n) (iterate body n) from
    fun z w read => (expand.fn z).trans (h z w read)
  clear expand
  induction n with
  | zero =>
    intro z w _
    have zero : Conv D (Loop.roll A step 0) (lam A (glob 97)) := .root .nz
    exact (zero.fn z).trans ((Conv.root .beta).trans (L .fault).conv)
  | succ n ih =>
    intro z w read
    exact (Loop.unroll A step z n).trans (act _ _ ih z w read)

theorem render_denotes (t : Path) (L : Library D) (pins : Loop.Pins D base)
    (e : Support D enc) (input : ∀ i, Denotes D (ρ i) (x i))
    (read : Reads D φ s) (r : Continues D κ env) (fuel : Nat) :
    Conv D (render mode base enc ρ (numeral fuel) φ κ t) (observe mode x fuel s env t).pack := by
  induction t generalizing φ s κ env with
  | returned _ a => exact (Conv.arg _ (Output.denotes L e input read a)).trans (one (L .returned) _).conv
  | trap =>
    simp only [render,observe]
    split
    · exact (L .denied).conv
    · exact (L .fault).conv
  | guard _ c t ih =>
    rw [render,observe]
    refine (two (L .guard) _ _).conv.trans
      ((L.branch (c.denotes L e input read) _ (glob 97)).trans ?_)
    cases c.eval x s
    · exact (L .fault).conv
    · exact ih read r
  | branch _ c _ _ ih jh =>
    rw [render,observe]
    refine (L.branch (c.denotes L e input read) _ _).trans ?_
    cases c.eval x s
    · exact jh read r
    · exact ih read r
  | resume _ edge =>
    apply r edge.key
    exact tuple_reads L e input read (.refl _)
  | enter _ edge t ih =>
    let key := edge.key
    let body := fun more v => observe mode x fuel v (install env key more) t
    let A := Loop.stateTy key.2
    let step := lam A (lam (A ⇒' glob 91) (render mode base enc (fun i => liftTwo (ρ i))
      (liftTwo (numeral fuel)) (Loop.bindings key.2 ♯1) (under κ key) t))
    have act : ∀ more g, Continuation D key.2 more g → ∀ z v,
        Reads D (Loop.bindings key.2 z) v → Conv D (step ⋆ z ⋆ more) (body g v).pack := by
      intro more g cont z v state
      exact (apply_step t key z more).trans (ih state (r.push cont))
    apply iterate_denotes L pins key.2 step body act fuel
    exact tuple_reads L e input read (.refl _)

def Denotation (D : Defs) (term : Term) (r : Nat → Answer) :=
  ∀ k, Conv D (term ⋆ numeral k) (r k).pack

theorem family_denotes (t : Path) (L : Library D) (pins : Loop.Pins D base)
    (e : Support D enc) (input : ∀ i, Denotes D (ρ i) (x i)) :
    Denotation D (family mode base enc ρ t) (run mode x t) := by
  intro k
  have restore : (fun i => sub (pushMany [numeral k]) (shift 1 (ρ i))) = ρ :=
    funext fun _ => inst_shift _ _
  refine (one (Red.refl (a := family mode base enc ρ t)) (numeral k)).conv.trans ?_
  rw [sub_render,restore]
  have nil : Continues D empty (fun _ _ => .fault) :=
    fun _ _ _ _ => (Conv.root .beta).trans (L .fault).conv
  simp only [empty,sub,Loop.sub_stateTy]
  exact render_denotes t L pins e input (empty_reads D) nil k

end Oath.BIR.Generic.Loops
