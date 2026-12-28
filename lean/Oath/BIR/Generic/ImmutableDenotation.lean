import Oath.BIR.Generic.ImmutableLibrary

/- A symbolic bind names a term in the existing environment. In addition
   to any uses of that term we emit the mandatory check at the instruction
   itself. In particular a dead result never erases a read or a call. -/
namespace Oath.BIR.Generic.Immutable
open Term
open Recursion (extend)
open Scalar (Answer)
set_option backward.match.sparseCases false

abbrev enc := Encoding.compact 0
abbrev Terms := Nat → Term

def Effect.value (v : Terms) (f : Term) (ρ : Terms) (φ : Bindings) : Effect → Term
  | .length s => size (v s)
  | .trunc a => glob 387 ⋆ a.code enc ρ φ
  | .read s i _ => glob 386 ⋆ v s ⋆ i.code enc ρ φ
  | .call _ a b => glob 94 ⋆ (f ⋆ a.code enc ρ φ ⋆ b.code enc ρ φ)

def readTest (xs i : Term) (b : Bounds) :=
  let valid := below i (size xs)
  match b with
  | .indexMax m => conjunction (lessEq i (compact m)) valid
  | _ => valid

def callTest (f a b : Term) :=
  conjunction (conjunction (within 32 a) (within 32 b)) (conjunction (below a b) (glob 92 ⋆ (f ⋆ a ⋆ b)))

def Effect.protect (v : Terms) (f : Term) (ρ : Terms) (φ : Bindings) (rest : Term) : Effect → Term
  | .read s i b => glob 99 ⋆ readTest (v s) (i.code enc ρ φ) b ⋆ rest
  | .call _ a b => glob 99 ⋆ callTest f (a.code enc ρ φ) (b.code enc ρ φ) ⋆ rest
  | _ => rest

def render (v : Terms) (f : Term) (ρ : Terms) (φ : Bindings) (κ : Term) : Path → Term
  | .returned _ a => glob 95 ⋆ a.code enc ρ φ
  | .resume _ (.inr ts) => κ ⋆ Loops.tuple enc ρ φ ts
  | .guard _ c t => glob 99 ⋆ c.code enc ρ φ ⋆ render v f ρ φ κ t
  | .branch _ c t u => glob 98 ⋆ c.code enc ρ φ ⋆ render v f ρ φ κ t ⋆ render v f ρ φ κ u
  | .enter _ (.inl op) t =>
    op.protect v f ρ φ (render v f (extend (op.value v f ρ φ) Z ρ) φ κ t)
  | .trap .. | .resume _ (.inl _) | .enter _ (.inr _) _ => glob 97

def replace (σ ρ : Terms) : Terms := fun i => sub σ (ρ i)

theorem sub_readTest (b : Bounds) :
    sub σ (readTest xs i b) = readTest (sub σ xs) (sub σ i) b := by
  cases b <;> simp only [readTest,conjunction,lessEq,below,size,sub,sub_compact,N]

theorem Effect.sub_value (e : Effect) :
    sub σ (e.value v f ρ φ) =
      e.value (replace σ v) (sub σ f) (replace σ ρ) (substBindings σ φ) := by
  cases e <;> simp only [value,replace,Loops.Word.sub_code,size,N,sub] <;> rfl

theorem Effect.sub_protect (e : Effect) :
    sub σ (e.protect v f ρ φ a) =
      e.protect (replace σ v) (sub σ f) (replace σ ρ) (substBindings σ φ) (sub σ a) := by
  cases e <;> simp only [protect,sub,sub_readTest,Loops.Word.sub_code,callTest,conjunction,within,
    lessEq,below,cap,sub_numeral,replace] <;> rfl

theorem sub_extend : replace σ (extend a Z ρ) = extend (sub σ a) Z (replace σ ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem sub_render (t : Path) :
    sub σ (render v f ρ φ κ t) =
      render (replace σ v) (sub σ f) (replace σ ρ) (substBindings σ φ) (sub σ κ) t := by
  induction t generalizing ρ with
  | resume _ e => cases e <;> simp only [render,sub,Loops.sub_tuple] <;> rfl
  | enter _ e t ih =>
    cases e <;> simp only [render,Effect.sub_protect,ih,sub_extend,Effect.sub_value,sub]
  | _ => simp only [render,sub,Loops.Word.sub_code,Loops.Cond.sub_code, *] <;> rfl

def Represents (D : Defs) (v : Terms) (xs : Views) := ∀ i, Conv D (v i) (quoteList (xs i))
def Computes (D : Defs) (f : Term) (call : Oracle) :=
  ∀ a b i j, Denotes D a i → Denotes D b j → Conv D (f ⋆ a ⋆ b) (call i j).pack

variable {D : Defs} {v ρ : Terms} {xs : Views} {call : Oracle}

theorem Pins.guard (l : Pins D) (p : Truth D c b) (t : Term) :
    Conv D (glob 99 ⋆ c ⋆ t) (if b then t else Answer.fault.pack) := by
  refine (two (l.base .guard) _ _).conv.trans ((l.base.branch p t (glob 97)).trans ?_)
  cases b
  · exact (l.base .fault).conv
  · exact .refl _

theorem Pins.readTest (l : Pins D) (a : Conv D z (quoteList ys)) (i : Denotes D u j) (b : Bounds) :
    Truth D (Immutable.readTest z u b) (permits j b && decide (j < ys.length)) := by
  have valid := l.base.lt i (l.length a)
  cases b with
  | checked | proved => exact valid
  | indexMax m => exact l.base.both (l.base.le i (l.number m)) valid

theorem Pins.callTest (l : Pins D) (calls : Computes D f call)
    (a : Denotes D u i) (b : Denotes D z j) :
    Truth D (Immutable.callTest f u z)
      ((decide (i < 2^32) && decide (j < 2^32)) && (decide (i < j) && (call i j).normal)) :=
  l.base.both (l.base.both (Scalar.fits l.base a (.refl _)) (Scalar.fits l.base b (.refl _)))
    (l.base.both (l.base.lt a b) ((Scalar.projections l.base (calls _ _ _ _ a b)).1))

theorem Effect.denotes (l : Pins D) (views : Represents D v xs) (calls : Computes D f call)
    (args : ∀ i, Denotes D (ρ i) (x i)) (state : Reads D φ w)
    (e : Effect) (rest : Term) (r : Nat → Answer)
    (ih : ∀ n, Denotes D (e.value v f ρ φ) n → Conv D rest (r n).pack) :
    Conv D (e.protect v f ρ φ rest)
      (match e.eval xs call x w with | none => Answer.fault.pack | some n => (r n).pack) := by
  have val (a : Loops.Word) := a.denotes l.base l.supported args state
  cases e with
  | length s => exact ih _ (l.length (views s))
  | trunc a => exact ih _ (l.trunc (val a))
  | read s i b =>
    refine (l.guard (l.readTest (views s) (val i) b) rest).trans ?_
    simp only [eval,V31.nth,slice_lookup]
    split
    · rename_i valid
      obtain ⟨perm,ok⟩ := Bool.and_eq_true_iff.mp valid
      rw [ite_eq_left perm,ite_eq_left (of_decide_eq_true ok)]
      exact ih _ (l.read (views s) (val i) (by rw [V31.nth,slice_lookup,ite_eq_left (of_decide_eq_true ok)]))
    · rename_i invalid
      by_cases perm : permits (i.eval x w) b = true
      · rw [ite_eq_left perm]
        have bad : ¬ i.eval x w < (xs s).length := fun h =>
          invalid (Bool.and_eq_true_iff.mpr ⟨perm,decide_eq_true h⟩)
        rw [ite_eq_right bad]
      · rw [ite_eq_right perm]
  | call _ a b =>
    refine (l.guard (l.callTest calls (val a) (val b)) rest).trans ?_
    have result := (Scalar.projections l.base (calls _ _ _ _ (val a) (val b))).2.2
    simp only [eval,Bool.and_eq_true,decide_eq_true_eq]
    by_cases valid : a.eval x w < 2^32 ∧ b.eval x w < 2^32 ∧ a.eval x w < b.eval x w
    · rw [ite_eq_left valid]
      cases u : call (a.eval x w) (b.eval x w) <;> rw [u] at result
      all_goals
        simp only [valid.1,valid.2.1,valid.2.2,Answer.normal,Bool.false_eq_true,true_and,
          ite_true,ite_false]
        first | exact .refl _ | exact ih _ result
    · rw [ite_eq_right valid,ite_eq_right (fun h => valid ⟨h.1.1,h.1.2,h.2.1⟩)]

theorem render_denotes (l : Pins D) (views : Represents D v xs) (calls : Computes D f call)
    (args : ∀ i, Denotes D (ρ i) (x i)) (state : Reads D φ w)
    (next : Loops.Continuation D fs κ k) (t : Path) (ok : uniform fs t = true) :
    Conv D (render v f ρ φ κ t) (observe xs call x w k t).pack := by
  induction t generalizing ρ x with
  | returned _ a =>
    exact (Conv.arg _ (a.denotes l.base l.supported args state)).trans (one (l.base .returned) _).conv
  | resume _ e =>
    cases e with
    | inl => contradiction
    | inr ts =>
      have shape : Loops.fields (Loops.schema ts) = fs := of_decide_eq_true ok
      subst fs
      apply next
      exact Loops.tuple_reads l.base l.supported args state (.refl _)
  | trap => exact (l.base .fault).conv
  | guard _ c t ih =>
    rw [render,observe]
    refine (l.guard (c.denotes l.base l.supported args state) _).trans ?_
    cases c.eval x w
    · exact .refl _
    · exact ih args ok
  | branch _ c t u ih jh =>
    rw [render,observe]
    refine (l.base.branch (c.denotes l.base l.supported args state) _ _).trans ?_
    cases c.eval x w
    · exact jh args (Bool.and_eq_true_iff.mp ok).2
    · exact ih args (Bool.and_eq_true_iff.mp ok).1
  | enter _ e t ih =>
    cases e with
    | inr => contradiction
    | inl op =>
      rw [render,observe]
      refine (op.denotes l views calls args state _
        (fun n => observe xs call (extend n 0 x) w k t) ?_).trans ?_
      · intro n h
        apply ih _ ok
        intro i
        cases i with
        | zero => exact h
        | succ i => cases i with
          | zero => exact .refl _
          | succ i => exact args i
      · cases op.eval xs call x w <;> exact .refl _

def lift (ρ : Terms) := fun i => shift 1 (ρ i)

theorem sub_lift (t : Term) : sub (up σ) (shift 1 t) = shift 1 (sub σ t) := by
  simp only [shift,sub_rename,rename_sub]
  rfl

theorem replace_lift (ρ : Terms) : replace (up σ) (lift ρ) = lift (replace σ ρ) :=
  funext fun _ => sub_lift _

namespace Body
open Loop (stateTy bindings)

def stepTerm (b : Body) (v : Terms) (f : Term) (ρ : Terms) :=
  let A := stateTy b.fields
  lam A (lam (A ⇒' glob 91)
    (render (lift (lift v)) (shift 1 (shift 1 f)) (lift (lift ρ)) (bindings b.fields ♯1) ♯0 b.visit))

def family (b : Body) (v : Terms) (f : Term) (ρ : Terms) :=
  let enter := glob 203 ⋆ stateTy b.fields ⋆ b.stepTerm (lift v) (shift 1 f) (lift ρ) ⋆ ♯0
  lam N (render (lift v) (shift 1 f) (lift ρ) emptyBindings enter b.initial)

theorem sub_stepTerm (b : Body) :
    sub σ (b.stepTerm v f ρ) = b.stepTerm (replace σ v) (sub σ f) (replace σ ρ) := by
  simp only [stepTerm,sub,Loop.sub_stateTy,sub_render,Loop.sub_bindings,replace_lift,sub_lift,up]
  rfl

theorem sub_family (b : Body) :
    sub σ (b.family v f ρ) = b.family (replace σ v) (sub σ f) (replace σ ρ) := by
  simp only [family,sub,sub_render,replace_lift,sub_lift,sub_stepTerm,Loop.sub_stateTy,up,N]
  rfl

theorem apply_stepTerm (b : Body) (state more : Term) :
    Conv D (b.stepTerm v f ρ ⋆ state ⋆ more)
      (render v f ρ (bindings b.fields state) more b.visit) := by
  have undo (t : Term) : sub (pushMany [more,state]) (shift 1 (shift 1 t)) = t := by
    simp only [shift,sub_rename]
    exact sub_var _
  have args (z : Terms) : replace (pushMany [more,state]) (lift (lift z)) = z :=
    funext fun _ => undo _
  refine (two (Red.refl (a := b.stepTerm v f ρ)) state more).conv.trans ?_
  rw [sub_render,Loop.sub_bindings,args,args,undo]
  exact .refl _

theorem apply_family (b : Body) (k : Nat) :
    Conv D (b.family v f ρ ⋆ numeral k)
      (render v f ρ emptyBindings (glob 203 ⋆ stateTy b.fields ⋆ b.stepTerm v f ρ ⋆ numeral k) b.initial) := by
  have undo (z : Terms) : replace (pushMany [numeral k]) (lift z) = z :=
    funext fun _ => inst_shift _ _
  have eq : sub (pushMany [numeral k]) (shift 1 f) = f := inst_shift _ _
  refine (one (Red.refl (a := b.family v f ρ)) (numeral k)).conv.trans ?_
  simp only [sub_render,sub,Loop.sub_stateTy,sub_stepTerm,undo,eq]
  exact .refl _

theorem denotes (b : Body) (l : Pins D) (views : Represents D v xs) (calls : Computes D f call)
    (args : ∀ i, Denotes D (ρ i) (x i)) (u : b.uniform) :
    Loops.Denotation D (b.family v f ρ) (b.run xs call x) := by
  intro k
  refine (b.apply_family k).trans (render_denotes l views calls args (empty_reads D) ?_ b.initial u.1)
  apply Loops.iterate_denotes l.base l.loop b.fields (b.stepTerm v f ρ)
    (fun more w => observe xs call x w more b.visit) _ k
  intro more r cont z w read
  exact (b.apply_stepTerm z more).trans (render_denotes l views calls args read cont b.visit u.2)

end Body
end Oath.BIR.Generic.Immutable
