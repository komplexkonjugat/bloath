import Oath.BIR.Generic.FirstHit

/- A consumer specifies typed clauses, never a path. Quantify all inputs
   before their bounds, in the order of the v31 parameters. A precondition
   that fails to evaluate is a fault, even on an excluded input. -/
namespace Oath.BIR.Generic.Scalar
open Term Model
set_option backward.match.sparseCases false

def Num.scoped (arity : Nat) (wide : Bool) : Num → Bool
  | .input i => i < arity
  | .lit n => n ≤ 64 || wide && decide (n < 2^64)
  | .add a b | .sub a b | .mul a b | .div a b | .rem a b | .shr a b =>
    a.scoped arity wide && b.scoped arity wide
  | .shl w a b | .zip _ w a b => w ≤ 64 && a.scoped arity wide && b.scoped arity wide
  | .narrow w a => w ≤ 64 && a.scoped arity wide
  | .half a => a.scoped arity wide

def Pred.scoped (arity : Nat) (wide : Bool) : Pred → Bool
  | .lit _ => true
  | .eq a b | .le a b | .lt a b => a.scoped arity wide && b.scoped arity wide
  | .fits _ a => a.scoped arity wide
  | .neg a => a.scoped arity wide
  | .both a b => a.scoped arity wide && b.scoped arity wide
  | .choose a b c => a.scoped arity wide && b.scoped arity wide && c.scoped arity wide

def Clause.scoped (arity : Nat) (wide : Bool) (c : Clause) :=
  c.value.scoped arity wide && c.defined.scoped arity wide

def Clause.guard (c : Clause) (k : Site) (t : Path) : Path :=
  match c.defined with
  | .lit true => t
  | d => .guard k d t

theorem Clause.guard_eval (c : Clause) (k : Site) (t : Path) (x : Inputs) :
    observe .contract x (c.guard k t) =
      if c.defined.eval x then observe .contract x t else .fault := by
  unfold guard
  split <;> simp_all only [observe,Pred.eval,ite_true]

inductive Promise where
  | any
  | predicate (c : Clause)
  | mean
  | firstHit (size : Nat) (written : Option Clause)

def Promise.scoped (arity : Nat) (wide : Bool) : Promise → Bool
  | .any => true
  | .predicate c => c.scoped (arity+1) wide
  | .mean => arity == 2
  | .firstHit n c => n == arity && 0 < n && n ≤ 8 && c.all (Clause.scoped (arity+1) wide)

def Promise.interface (params : List Ty) (result : Ty) : Promise → Bool
  | .firstHit n _ => decide (result = .u64 ∧ params = List.replicate n .bool)
  | _ => (result::params).all (fun t => t matches .u8 | .u16 | .u32 | .u64)

def Promise.pins (m : Module) (loops : Bool) : Promise → Bool
  | .firstHit .. => loops && Loops.FirstHit.pinned m
  | _ => true

def withResult (ρ : Vars) := push ♯0 (fun i => shift 1 (ρ i))

def Promise.code (enc : Encoding) (ρ : Vars) : Promise → Term
  | .any => glob 106
  | .predicate c => lam N (holdsT ((c.defined.conj c.value).code enc (withResult ρ)))
  | .mean => glob 108 ⋆ ρ 0 ⋆ ρ 1
  | .firstHit n none => Loops.FirstHit.code enc ρ n
  | .firstHit n (some c) => lam N (andT (shift 1 (Loops.FirstHit.code enc ρ n) ⋆ ♯0)
      (holdsT ((c.defined.conj c.value).code enc (withResult ρ))))

def Promise.holds (x : Inputs) (n : Nat) : Promise → Prop
  | .any => True
  | .predicate c => c.eval (fun | 0 => n | i+1 => x i) = some true
  | .mean => Mean (x 0) (x 1) n
  | .firstHit size none => Loops.FirstHit size x n
  | .firstHit size (some c) =>
    Loops.FirstHit size x n ∧ c.eval (fun | 0 => n | i+1 => x i) = some true

theorem Promise.sub_code (p : Promise) :
    sub σ (p.code enc ρ) = p.code enc (fun i => sub σ (ρ i)) := by
  have eq : (fun i => sub (up σ) (withResult ρ i)) = withResult (fun i => sub σ (ρ i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact sub_shift_one σ (ρ i)
  cases p with
  | any | mean => rfl
  | predicate c => simp only [code,holdsT,N,sub,Pred.sub_code,eq]
  | firstHit n c =>
    cases c <;> simp only [code,andT,holdsT,N,sub,sub_shift_one,up,Loops.FirstHit.sub_code,Pred.sub_code,eq]

private theorem written {enc : Encoding} {x : Inputs} (h : Checked m D) (L : Library D) (e : Support D enc)
    (args : ∀ i, Denotes D (ρ i) (x i)) (c : Clause)
    (val : Has D t (holdsT (inst ((c.defined.conj c.value).code enc (withResult ρ)) (numeral n)))) :
    c.eval (fun | 0 => n | i+1 => x i) = some true := by
  let bind : Inputs := fun | 0 => n | i+1 => x i
  rw [inst,Pred.sub_code] at val
  have ok : (c.defined.conj c.value).eval bind = true := by
    apply h.holds L val
    apply Pred.denotes L e
    intro i
    cases i with
    | zero => exact .refl _
    | succ i =>
      change Denotes D (inst (shift 1 (ρ i)) (numeral n)) (x i)
      rw [inst_shift]
      exact args i
  rw [Pred.conj_eval,Bool.and_eq_true] at ok
  change c.eval bind = some true
  rw [Clause.eval,ite_eq_left ok.1,ok.2]

theorem Promise.sound {enc : Encoding} (h : Checked m D) (L : Library D) (e : Support D enc)
    (args : ∀ i, Denotes D (ρ i) (x i)) (post : Promise)
    (pins : post.pins m loops = true)
    (proof : Has D t (post.code enc ρ ⋆ numeral n)) : post.holds x n := by
  cases post with
  | any => exact trivial
  | mean => exact h.mean L proof (args 0) (args 1) (.refl _)
  | predicate c => exact written h L e args c (proof.cast (.root .beta))
  | firstHit size c =>
    have ok := (Bool.and_eq_true_iff.mp pins).2
    cases c with
    | none => exact Loops.FirstHit.sound L e args h ok proof
    | some c =>
      have pair : Has D t (andT (inst (shift 1 (Loops.FirstHit.code enc ρ size)) (numeral n) ⋆ numeral n)
          (holdsT (inst ((c.defined.conj c.value).code enc (withResult ρ)) (numeral n)))) :=
        proof.cast (.root .beta)
      rw [inst_shift] at pair
      obtain ⟨_,_,hit,promise⟩ := h.split L pair
      exact ⟨Loops.FirstHit.sound L e args h ok hit,written h L e args c promise⟩

def values (xs : List Nat) : Inputs := fun i => (V31.nth xs i).getD 0

def Represents (ts : List Ty) (x : Inputs) :=
  InBounds ts x ∧ ∀ i, ts.length ≤ i → x i = 0

-- Check the actual number of witness components and each individual
-- width. No padding or truncation can change the admission witness.
def witnessOk : List Ty → List Nat → Bool
  | [],[] => true
  | t::ts,n::ns => decide (n < 2^t.bits) && witnessOk ts ns
  | _,_ => false

theorem witness_represents (ok : witnessOk ts ns = true) : Represents ts (values ns) := by
  induction ts generalizing ns with
  | nil =>
    cases ns with
    | nil => exact ⟨fun _ _ h => (nomatch h),fun _ _ => rfl⟩
    | cons => contradiction
  | cons t ts ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨bound,pad⟩ := ih rest
      constructor
      · intro i u get
        cases i with
        | zero => cases get; exact of_decide_eq_true small
        | succ i => exact bound i u get
      · intro i outside
        cases i with
        | zero => exact False.elim (Nat.not_succ_le_zero _ outside)
        | succ i => exact pad i (Nat.le_of_succ_le_succ outside)

def bounds (goal : Vars → Term) : List Ty → Nat → Vars → Term
  | [],_,ρ => goal ρ
  | t::ts,i,ρ => (glob 55 ⋆ numeral t.bits ⋆ ρ i) ⇒' bounds goal ts (i+1) (fun j => shift 1 (ρ j))

def quantify (goal : Vars → Term) : Nat → Nat → Vars → Term
  | 0,_,ρ => goal ρ
  | n+1,i,ρ => N ⇒' quantify goal n (i+1) (fun j => if j = i then ♯0 else shift 1 (ρ j))

private theorem pushed (a : Term) (σ : Vars) (t : Term) :
    sub (push a σ) (shift 1 t) = sub σ t := by
  rw [shift,sub_rename]
  rfl

private theorem instantiate_bounds {x : Inputs} (h : Checked m D) (L : Library D)
    (natural : ∀ σ ρ, sub σ (goal ρ) = goal (fun i => sub σ (ρ i)))
    (proof : Has D f (sub σ (bounds goal ts i ρ)))
    (args : ∀ j, sub σ (ρ j) = numeral (x j))
    (small : ∀ j t, V31.nth ts j = some t → x (i+j) < 2^t.bits) :
    ∃ p, Has D p (goal (fun j => numeral (x j))) := by
  induction ts generalizing i σ ρ f with
  | nil =>
    rw [bounds,natural,funext args] at proof
    exact ⟨_,proof⟩
  | cons t ts ih =>
    rw [bounds] at proof
    have fit := fit_proof L (small 0 t rfl)
    have step := h.ap proof (x := con .refl ⋆ B ⋆ lessEq (numeral (x i)) (glob 45 ⋆ numeral t.bits))
      (by simp only [sub,sub_numeral,args]; exact fit)
    refine ih step (fun j => (pushed ..).trans (args j)) ?_
    intro j u read
    rw [Nat.add_right_comm,Nat.add_assoc]
    exact small (j+1) u read

theorem instantiate (h : Checked m D) (L : Library D)
    (natural : ∀ σ ρ, sub σ (goal ρ) = goal (fun i => sub σ (ρ i)))
    (proof : Has D f (quantify (bounds goal ts 0) ts.length 0 (fun _ => Z)))
    (valid : Represents ts x) : ∃ p, Has D p (goal (fun j => numeral (x j))) := by
  have aux (n i) (σ ρ : Vars) (g)
      (fn : Has D g (sub σ (quantify (bounds goal ts 0) n i ρ)))
      (args : ∀ j, j < i ∨ i+n ≤ j → sub σ (ρ j) = numeral (x j)) :
      ∃ p, Has D p (goal (fun j => numeral (x j))) := by
    induction n generalizing i g σ ρ with
    | zero =>
      rw [quantify] at fn
      refine instantiate_bounds h L natural fn (fun j => args j (Nat.lt_or_ge j i)) ?_
      intro j t read
      rw [Nat.zero_add]
      exact valid.1 j t read
    | succ n ih =>
      rw [quantify] at fn
      refine ih (i+1) _ _ _ (h.ap fn (numeral_typed D (x i))) ?_
      intro j known
      split
      · subst j; rfl
      · next ne =>
        rw [pushed]
        apply args
        rcases known with left | right
        · exact .inl (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ left) ne)
        · rw [Nat.add_right_comm,Nat.add_assoc] at right
          exact .inr right
  rw [← sub_var (quantify ..)] at proof
  refine aux _ _ _ _ _ proof ?_
  intro j known
  rw [valid.2 j (by simpa only [Nat.not_lt_zero, false_or,Nat.zero_add] using known)]
  rfl

end Oath.BIR.Generic.Scalar
