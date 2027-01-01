import Oath.BIR.Generic.Certificate
import Oath.BIR.Generic.Legacy

/- The input variables have mathematical, nonnegative values. Operations
   are total in the term language. A separate, ordered guard reserves their
   machine meaning for the representable case, including inferred checks. -/
namespace Oath.BIR.Generic.Scalar
set_option backward.match.sparseCases false

inductive Num where
  | input (i : Nat)
  | lit (n : Nat)
  | add (a b : Num)
  | sub (a b : Num)
  | mul (a b : Num)
  | half (a : Num)
  | div (a b : Num)
  | rem (a b : Num)
  | narrow (width : Nat) (a : Num)
  | zip (either : Bool) (width : Nat) (a b : Num)
  | shl (width : Nat) (a b : Num)
  | shr (a b : Num)

inductive Pred where
  | lit (b : Bool)
  | eq (a b : Num)
  | le (a b : Num)
  | lt (a b : Num)
  | fits (t : Ty) (a : Num)
  | neg (a : Pred)
  | both (a b : Pred)
  | choose (a b c : Pred)

abbrev Inputs := Nat → Nat

def Num.eval (x : Inputs) : Num → Nat
  | .input i => x i
  | .lit n => n
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .half a => a.eval x / 2
  | .div a b => if b.eval x = 0 then a.eval x else a.eval x / b.eval x
  | .rem a b => if b.eval x = 0 then 0 else a.eval x % b.eval x
  | .narrow w a => a.eval x % 2^w
  | .zip op w a b => bits (if op then (· || ·) else (· && ·)) w (a.eval x) (b.eval x)
  | .shl w a b => (a.eval x * 2^b.eval x) % 2^w
  | .shr a b => a.eval x / 2^b.eval x

def Pred.eval (x : Inputs) : Pred → Bool
  | .lit b => b
  | .eq a b => decide (a.eval x = b.eval x)
  | .le a b => decide (a.eval x ≤ b.eval x)
  | .lt a b => decide (a.eval x < b.eval x)
  | .fits t a => decide (a.eval x < 2 ^ t.bits)
  | .neg a => !a.eval x
  | .both a b => a.eval x && b.eval x
  | .choose a b c => if a.eval x then b.eval x else c.eval x

-- The execution bridge cancels a leading negation on BoolNot. Written
-- clauses retain their original syntax when the consumer builds the roots.
def Pred.invert : Pred → Pred
  | .neg a => a
  | a => .neg a

theorem Pred.invert_eval (b : Pred) (x : Inputs) : b.invert.eval x = !b.eval x := by
  cases b <;> simp only [invert,eval,Bool.not_not]

-- A source expression has an independent definedness obligation. In
-- particular, a failed operation inside `requires` cannot deny the input.
structure Clause where
  value : Pred
  defined : Pred := .lit true

def Pred.conj (a b : Pred) := match a,b with
  | .lit true,_ => b
  | _,.lit true => a
  | _,_ => Pred.both a b

theorem Pred.conj_eval (a b : Pred) (x) :
    (a.conj b).eval x = (a.eval x && b.eval x) := by
  unfold conj
  split <;> simp [eval]

def Clause.join (either : Bool) (a b : Clause) : Clause :=
  let value := if either then Pred.choose a.value (.lit true) b.value else .both a.value b.value
  let next := match b.defined with
    | .lit true => Pred.lit true
    | d => if either then .choose a.value (.lit true) d else .choose a.value d (.lit true)
  ⟨value,a.defined.conj next⟩

def Clause.eval (x : Inputs) (c : Clause) : Option Bool :=
  if c.defined.eval x then some (c.value.eval x) else none

theorem Clause.short_circuit (either : Bool) (a b : Clause) (x) :
    (join either a b).eval x =
      (a.eval x).bind (fun v => if v = either then some v else b.eval x) := by
  have next (d : Pred) :
      (match d with
       | .lit true => Pred.lit true
       | t => if either then Pred.choose a.value (.lit true) t else .choose a.value t (.lit true)).eval x =
      if a.value.eval x = either then true else d.eval x := by
    split <;> cases either <;> cases h : a.value.eval x <;> simp [Pred.eval,h]
  simp only [join,eval,Pred.conj_eval,next]
  cases either <;> cases h : a.value.eval x <;> cases a.defined.eval x <;> simp [Pred.eval,h]

abbrev Output := Return Pred Num

def Output.eval (x : Inputs) : Output → Nat
  | .num e => e.eval x
  | .bit b => (b.eval x).toNat

abbrev Path := Certificate Pred Num Empty

def check (site : Site) : Option Pred → Path → Path
  | none,t => t
  | some c,t => .guard site c t

inductive Answer where
  | returned (n : Nat)
  | denied
  | fault
  deriving DecidableEq

def Answer.normal : Answer → Bool
  | .returned _ => true
  | _ => false

def Answer.excluded : Answer → Bool
  | .denied => true
  | _ => false

def Answer.value : Answer → Nat
  | .returned n => n
  | _ => 0

def observe (mode : Mode) (x : Inputs) : Path → Answer
  | .returned _ v => .returned (Output.eval x v)
  | .trap _ k _ entry => if mode = .contract ∧ entry ∧ k = 4 then .denied else .fault
  | .guard _ c t => if c.eval x then observe mode x t else .fault
  | .branch _ c t f => if c.eval x then observe mode x t else observe mode x f
  | .enter _ e _ | .resume _ e => nomatch e

inductive Register where
  | num (ty : Ty) (value : Num)
  | bit (value : Pred)

def Register.eval (x : Inputs) : Register → Nat
  | .num _ e => e.eval x
  | .bit b => (b.eval x).toNat

def Register.Valid (x : Inputs) : Register → Prop
  | .num t a => a.eval x < 2^t.bits
  | .bit _ => True

def divide (t : Ty) (a b : Num) : Num :=
  match b with
  | .lit 2 => if t = .i64 then .div a b else .half a
  | _ => .div a b

theorem divide_eval (x : Inputs) (t : Ty) (a b : Num) (h : 0 < b.eval x) :
    (divide t a b).eval x = a.eval x / b.eval x := by
  unfold divide
  split
  · split <;> rfl
  · simp only [Num.eval,ite_eq_right (Nat.ne_of_gt h)]

def binary (t : Ty) (a b : Num) : Bin → Register × Option Pred
  | .add => (.num t (.add a b),some (.fits t (.add a b)))
  | .sub =>
    let order := Pred.le b a
    (.num t (.sub a b),some (if t = .i64 then .both order (.fits t (.sub a b)) else order))
  | .mul => (.num t (.mul a b),some (.fits t (.mul a b)))
  | .div => (.num t (divide t a b),some (.lt (.lit 0) b))
  | .rem => (.num t (.rem a b),some (.lt (.lit 0) b))
  | .bitAnd => (.num t (.zip false t.width a b),none)
  | .bitOr => (.num t (.zip true t.width a b),none)
  | .shl => (.num t (.shl t.width a b),some (.lt b (.lit t.width)))
  | .shr => (.num t (.shr a b),some (.lt b (.lit t.width)))
  | .eq => (.bit (.eq a b),none)
  | .ne => (.bit (.neg (.eq a b)),none)
  | .lt => (.bit (.lt a b),none)
  | .le => (.bit (.le a b),none)
  | .gt => (.bit (.lt b a),none)
  | .ge => (.bit (.le b a),none)

def allowed (t : Ty) : Bin → Bool
  | .bitAnd | .bitOr | .shl | .shr => decide (t ≠ .i64)
  | _ => true

def passes (x : Inputs) (c : Option Pred) := (c.map (Pred.eval x)).getD true

private theorem quotient_small (ha : a < m) (pos : 0 < b) : a/b < m :=
  (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ pos))

-- The two guard modes differ on failure only. A negative signed
-- difference is outside the nonnegative profile, even without overflow.
theorem binary_pass {t : Ty} {x : Inputs} {a b : Num}
    (ha : a.eval x < 2^t.bits) (ok : allowed t op)
    (pass : passes x (binary t a b op).2) (inf : Bool) (o : Origin) :
    let v := (binary t a b op).1
    v.Valid x ∧ (t = .i64 → op = .sub → b.eval x ≤ a.eval x) ∧
      arithmetic t op inf o (a.eval x) (b.eval x) (fun n => .stop (.normal n)) =
        .stop (.normal (v.eval x)) := by
  cases op <;> simp only [binary,passes,Option.map_some,Option.getD_some,Pred.eval,
    Num.eval,decide_eq_true_eq,allowed,Register.Valid,Register.eval,arithmetic] at *
  case add | mul => exact ⟨of_decide_eq_true pass,by simp,ite_eq_left (of_decide_eq_true pass)⟩
  case sub =>
    have small := Nat.lt_of_le_of_lt (Nat.sub_le (a.eval x) (b.eval x)) ha
    by_cases signed : t = .i64
    · subst t
      simp only [ite_true,Pred.eval,Bool.and_eq_true,decide_eq_true_eq] at pass
      exact ⟨small,fun _ _ => pass.1,by rw [ite_eq_left rfl]; exact ite_eq_left pass⟩
    · simp only [ite_eq_right signed,Pred.eval,decide_eq_true_eq] at pass
      exact ⟨small,by simp [signed],by rw [ite_eq_right signed,ite_eq_left pass]⟩
  case div =>
    have pos := of_decide_eq_true pass
    rw [divide_eval x t a b pos,ite_eq_right (Nat.ne_of_gt pos)]
    exact ⟨quotient_small ha pos,by simp,rfl⟩
  case rem =>
    simp only [ite_eq_right (Nat.ne_of_gt (of_decide_eq_true pass))]
    exact ⟨Nat.lt_of_le_of_lt (Nat.mod_le ..) ha,by simp,trivial⟩
  case bitAnd | bitOr =>
    rw [Ty.bits,ite_eq_right ok]
    exact ⟨bits_range ..,by simp,rfl⟩
  case shl =>
    rw [Ty.bits,ite_eq_right ok,ite_eq_left (of_decide_eq_true pass),Nat.shiftLeft_eq]
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),by simp,rfl⟩
  case shr =>
    rw [ite_eq_left (of_decide_eq_true pass),Nat.shiftRight_eq_div_pow]
    exact ⟨quotient_small ha (Nat.two_pow_pos _),by simp,rfl⟩
  all_goals exact ⟨trivial,by simp,trivial⟩

end Oath.BIR.Generic.Scalar
