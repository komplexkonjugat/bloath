import Oath.BIR.Generic.Numerals
import Oath.BIR.Generic.Quoted

/- Quote the same certificate twice: once under the input binders and
   once at the independent admission witness. Coordinates are erased only
   after reconstruction; branches and guards remain in evaluation order. -/
namespace Oath.BIR.Generic.Scalar
open Term
set_option backward.match.sparseCases false

abbrev Vars := Nat → Term

def number : Encoding → Nat → Term
  | .unsigned _ => numeral
  | .compact _ | .signed => compact

def product : Encoding → Term
  | .unsigned _ => productBody
  | .compact _ | .signed => glob 127

def bound (enc : Encoding) (t : Ty) (a : Term) :=
  if enc = .signed ∧ t = .i64 then glob 194 ⋆ a else lessEq a (glob 45 ⋆ enc.width t.bits)

structure Support (D : Defs) (enc : Encoding) : Prop where
  mul : Red D (product enc) productBody
  literal : ∀ n, Denotes D (number enc n) n
  signed : enc = .signed → Red D (glob 194) signedBound

def Num.code (enc : Encoding) (ρ : Vars) : Num → Term
  | .input i => ρ i
  | .lit n => number enc n
  | .add a b => plus (a.code enc ρ) (b.code enc ρ)
  | .sub a b => glob 62 ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .mul a b => product enc ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .half a => glob 52 ⋆ a.code enc ρ
  | .div a b => glob 78 ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .rem a b => glob 79 ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .narrow w a => Words.narrow (numeral w) (a.code enc ρ)
  | .zip op w a b => Words.fold op w ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .shl w a b => Words.narrow (numeral w) (product enc ⋆ a.code enc ρ ⋆ Words.power (b.code enc ρ))
  | .shr a b => glob 78 ⋆ a.code enc ρ ⋆ Words.power (b.code enc ρ)

deriving instance DecidableEq for Num

namespace Num
open Quoted

-- Two different shifts can have the very same large left operand.
-- Only leaves and mismatched constructors use the derived decision.
def same (a b : Num) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .add x y, .add u v => binaryEq add.inj (same x u) fun _ => same y v
    | .sub x y, .sub u v => binaryEq sub.inj (same x u) fun _ => same y v
    | .mul x y, .mul u v => binaryEq mul.inj (same x u) fun _ => same y v
    | .half x, .half y => @decidable_of_iff _ _ ⟨congrArg half,half.inj⟩ (same x y)
    | .div x y, .div u v => binaryEq div.inj (same x u) fun _ => same y v
    | .rem x y, .rem u v => binaryEq rem.inj (same x u) fun _ => same y v
    | .narrow w x, .narrow k u => binaryEq narrow.inj (decEq w k) fun _ => same x u
    | .zip o w x y, .zip p k u v =>
      @decidable_of_iff _ _ ⟨by rintro ⟨rfl,rfl,rfl,rfl⟩; rfl,zip.inj⟩
        (nextField (decEq o p) fun _ => nextField (decEq w k) fun _ =>
          nextField (same x u) fun _ => same y v)
    | .shl w x y, .shl k u v =>
      @decidable_of_iff _ _ ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,shl.inj⟩
        (nextField (decEq w k) fun _ => nextField (same x u) fun _ => same y v)
    | .shr x y, .shr u v => binaryEq shr.inj (same x u) fun _ => same y v
    | _, _ => inferInstance
termination_by structural a

private def build (enc : Encoding) (ρ : Vars) (t : Num) (c : Cache (code enc ρ)) :
    Quoted.Result (code enc ρ) t :=
  save same t (match (motive := (v : Num) → Build (code enc ρ) v) t with
    | .input i => fun s => (⟨ρ i,rfl⟩,s)
    | .lit n => fun s => (⟨number enc n,rfl⟩,s)
    | .add a b => combine plus (build enc ρ a) (build enc ρ b) rfl
    | .sub a b => combine (fun x y => glob 62 ⋆ x ⋆ y) (build enc ρ a) (build enc ρ b) rfl
    | .mul a b => combine (fun x y => product enc ⋆ x ⋆ y) (build enc ρ a) (build enc ρ b) rfl
    | .half a => unary (glob 52 ⋆ ·) (build enc ρ a) rfl
    | .div a b => combine (fun x y => glob 78 ⋆ x ⋆ y) (build enc ρ a) (build enc ρ b) rfl
    | .rem a b => combine (fun x y => glob 79 ⋆ x ⋆ y) (build enc ρ a) (build enc ρ b) rfl
    | .narrow w a => unary (Words.narrow (numeral w)) (build enc ρ a) rfl
    | .zip op w a b => combine (fun x y => Words.fold op w ⋆ x ⋆ y) (build enc ρ a) (build enc ρ b) rfl
    | .shl w a b => combine (fun x y => Words.narrow (numeral w) (product enc ⋆ x ⋆ Words.power y))
        (build enc ρ a) (build enc ρ b) rfl
    | .shr a b => combine (fun x y => glob 78 ⋆ x ⋆ Words.power y) (build enc ρ a) (build enc ρ b) rfl) c

def cached (enc : Encoding) (ρ : Vars) (a : Num) := (build enc ρ a (fun _ => none)).1.val

@[csimp] theorem code_cached : code = cached := by
  funext enc ρ a
  exact (build enc ρ a (fun _ => none)).1.property.symm

end Num

def Pred.code (enc : Encoding) (ρ : Vars) : Pred → Term
  | .lit b => boolean b
  | .eq a b => glob 37 ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .le a b => lessEq (a.code enc ρ) (b.code enc ρ)
  | .lt a b => below (a.code enc ρ) (b.code enc ρ)
  | .fits t a => bound enc t (a.code enc ρ)
  | .neg a => glob 82 ⋆ a.code enc ρ
  | .both a b => glob 16 ⋆ a.code enc ρ ⋆ b.code enc ρ
  | .choose a b c => glob 11 ⋆ B ⋆ a.code enc ρ ⋆ b.code enc ρ ⋆ c.code enc ρ

-- The producer encodes a Boolean only at the return boundary. Preserve
-- the predicate itself for branch tests and the exact slot for `bit`.
def Output.code (enc : Encoding) (ρ : Vars) : Output → Term
  | .num a => a.code enc ρ
  | .bit c => glob 84 ⋆ c.code enc ρ

def branch (enc : Encoding) (ρ : Vars) (c : Pred) (yes no : Term) :=
  match c with
  | .lit true => yes
  | .lit false => no
  | _ => glob 98 ⋆ c.code enc ρ ⋆ yes ⋆ no

def render (mode : Mode) (enc : Encoding) (ρ : Vars) : Path → Term
  | .returned _ a => glob 95 ⋆ Output.code enc ρ a
  | .trap _ k _ entry => if mode = .contract ∧ entry ∧ k = 4 then glob 96 else glob 97
  | .guard _ c t => glob 99 ⋆ c.code enc ρ ⋆ render mode enc ρ t
  | .branch _ c t f => branch enc ρ c (render mode enc ρ t) (render mode enc ρ f)
  | .enter _ e _ | .resume _ e => nomatch e

theorem Num.sub_code (a : Num) :
    Term.sub σ (a.code enc ρ) = a.code enc (fun i => Term.sub σ (ρ i)) := by
  have cl : Term.sub σ (product enc) = product enc := by cases enc <;> rfl
  have lit (n : Nat) : Term.sub σ (number enc n) = number enc n := by
    cases enc <;> first | exact sub_numeral n σ | exact sub_compact n
  induction a <;> simp only [code,plus,Term.sub,Words.sub_fold,Words.narrow,Words.power,
    sub_numeral,S, *] <;> rfl

theorem Pred.sub_code (c : Pred) :
    sub σ (c.code enc ρ) = c.code enc (fun i => sub σ (ρ i)) := by
  induction c with
  | lit b => cases b <;> rfl
  | fits t a =>
    simp only [code,bound]
    split <;> simp only [lessEq,sub,Num.sub_code,Encoding.sub_width]
  | _ => simp only [code,lessEq,below,sub,Num.sub_code,B, *]

theorem Output.sub_code (a : Output) :
    sub σ (a.code enc ρ) = a.code enc (fun i => sub σ (ρ i)) := by
  cases a <;> simp only [code,sub,Num.sub_code,Pred.sub_code]

theorem sub_render (t : Path) :
    sub σ (render mode enc ρ t) = render mode enc (fun i => sub σ (ρ i)) t := by
  induction t with
  | enter _ e | resume _ e => exact nomatch e
  | trap => simp only [render]; split <;> rfl
  | branch _ c _ _ a b =>
    simp only [render,branch]
    split <;> simp only [sub,Pred.sub_code,a,b]
  | _ => simp only [render,sub,Output.sub_code,Pred.sub_code, *]

def Answer.normal : Answer → Bool
  | .returned _ => true
  | _ => false

def Answer.excluded : Answer → Bool
  | .denied => true
  | _ => false

def Answer.value : Answer → Nat
  | .returned n => n
  | _ => 0

def Answer.pack (a : Answer) := flags (boolean a.normal) (boolean a.excluded) (numeral a.value)

variable {D : Defs} {enc : Encoding} {ρ : Vars} {x : Inputs}
variable (L : Library D) (support : Support D enc) (args : ∀ i, Denotes D (ρ i) (x i))
include L support args

theorem Num.denotes (a : Num) : Denotes D (a.code enc ρ) (a.eval x) := by
  induction a with
  | input i => exact args i
  | lit n => exact support.literal n
  | add _ _ p q => exact L.add p q
  | sub _ _ p q => exact L.sub p q
  | mul _ _ p q => exact L.product support.mul p q
  | half _ p => exact Scalar.half L p
  | div _ _ p q => exact (divmod L p q).1
  | rem _ _ p q => exact (divmod L p q).2
  | narrow w _ p => exact Scalar.narrow L p w
  | zip op w _ _ p q => exact Scalar.zip L op w p q
  | shl w _ _ p q => exact Scalar.narrow L (L.product support.mul p (power L q)) w
  | shr _ _ p q =>
    have v := (divmod L p (power L q)).1
    rw [quotient,ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos _))] at v
    exact v

theorem Pred.denotes (c : Pred) : Truth D (c.code enc ρ) (c.eval x) := by
  induction c with
  | lit => exact .refl _
  | eq a b => exact L.same (a.denotes L support args) (b.denotes L support args)
  | le a b => exact L.le (a.denotes L support args) (b.denotes L support args)
  | lt a b => exact L.lt (a.denotes L support args) (b.denotes L support args)
  | fits t a =>
    have v := a.denotes L support args
    simp only [code,bound]
    split
    · next sign =>
      obtain ⟨eq,rfl⟩ := sign
      exact (one (support.signed eq) _).conv.trans (Scalar.fits L v (k := 63) (.refl _))
    · exact Scalar.fits L v (L.width enc t.bits)
  | neg _ a => exact L.neg a
  | both _ _ a b => exact L.both a b
  | choose a _ _ u v w =>
    refine (L.choose B u _ _).trans ?_
    rw [eval]
    cases a.eval x
    · exact w
    · exact v

theorem Output.denotes (a : Output) : Denotes D (a.code enc ρ) (a.eval x) := by
  cases a with
  | num n => exact n.denotes L support args
  | bit c => exact L.bit (c.denotes L support args)

theorem branch_denotes (c : Pred) (t f : Term) :
    Conv D (branch enc ρ c t f) (if c.eval x then t else f) := by
  unfold branch
  split
  · exact .refl _
  · exact .refl _
  · exact L.branch (c.denotes L support args) _ _

theorem render_denotes (t : Path) :
    Conv D (render mode enc ρ t) (observe mode x t).pack := by
  induction t with
  | enter _ e | resume _ e => exact nomatch e
  | returned _ a => exact (Conv.arg _ (Output.denotes L support args a)).trans (one (L .returned) _).conv
  | trap =>
    simp only [render,observe]
    split
    · exact (L .denied).conv
    · exact (L .fault).conv
  | guard _ c t ih =>
    rw [render,observe]
    refine (two (L .guard) _ _).conv.trans
      ((L.branch (c.denotes L support args) _ (glob 97)).trans ?_)
    cases c.eval x
    · exact (L .fault).conv
    · exact ih
  | branch _ c _ _ a b =>
    rw [render,observe]
    refine (branch_denotes L support args c _ _).trans ?_
    cases c.eval x
    · exact b
    · exact a

end Oath.BIR.Generic.Scalar
