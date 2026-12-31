import Oath.X64.LLVM.Loops.Validate
import Oath.BIR.Generic.SafetySimd

/- A result name denotes the bits chosen by one actual instruction.
   In particular the low word of a register is never a certificate for
   the other lanes. A branch records a fact about the chosen words. -/
namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic
open Loops (Facts TrueAt Same free)
set_option backward.match.sparseCases false

inductive Operation where
  | arithmetic (tag lane : Nat)
  | extreme (maximum : Bool) (lane : Nat)
  | compare (tag : Nat)
  | unary (tag : Nat)
  | trunc (width : Nat)
  | upper (width : Nat)
  | signed (width : Nat)
  deriving DecidableEq

def Operation.means (f : FP) (a b z : Nat) : Operation → Prop
  | .arithmetic tag _ => Produced f (f.binary tag a b) z
  | .extreme maximum _ => GroundVector.extremum f maximum a b = z
  | .compare tag => f.binary tag a b = z
  | .unary k => Produced f (f.math k a) z
  | .trunc w => SSE.toInt f w a = z
  | .upper w => (if f.predicate 25 a b then 2^(w-1)-1 else SSE.toInt f w a) = z
  | .signed w => f.toInt w true a = z

structure Record where
  op : Operation
  format : FP
  left : Expr
  right : Expr
  result : Expr

def Record.valid (ρ : Inputs) (e : Record) :=
  e.op.means e.format (e.left.eval ρ) (e.right.eval ρ) (e.result.eval ρ)

def Record.freeAt (k : Nat) (e : Record) :=
  free k e.left && free k e.right && free k e.result

structure Log where
  facts : Facts := []
  rows : List Record := []

def Log.Valid (l : Log) (ρ : Inputs) := TrueAt l.facts ρ ∧ ∀ e ∈ l.rows, e.valid ρ

def Log.freeAt (l : Log) (k : Nat) :=
  l.facts.all (Loops.Fact.freeAt k) && l.rows.all (Record.freeAt k)

theorem Log.fresh {l : Log} (env : l.Valid ρ) (same : Same k ρ σ) (ok : l.freeAt k) : l.Valid σ := by
  obtain ⟨facts,rows⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨same.facts facts env.1,fun e mem => ?_⟩
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows _ mem)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  rw [Record.valid,← same.expr a,← same.expr b,← same.expr c]
  exact env.2 _ mem

def Log.lookup (l : Log) (op : Operation) (f : FP) (x y : Expr) : Option Expr :=
  (l.rows.find? fun e => decide (e.op = op ∧ e.format = f ∧ e.left = x ∧ e.right = y)).map (·.result)

variable {l : Log} {ρ : Inputs} {f : FP}

theorem Log.found (env : l.Valid ρ) (ok : l.lookup op f x y = some z) :
    op.means f (x.eval ρ) (y.eval ρ) (z.eval ρ) := by
  obtain ⟨e,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  have h := List.find?_some hit
  obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true h
  exact env.2 _ (List.mem_of_find?_eq_some hit)

theorem commute (f : FP) (a b : Nat) : f.binary 16 a b = f.binary 16 b a := by
  simp only [FP.binary,ite_eq_right (by decide : ¬21 ≤ 16)]
  simp only [or_comm]
  split
  · rfl
  simp only [FP.add]
  simp only [or_comm]
  split
  · next inf =>
    by_cases h : f.mag a = f.infinity <;> by_cases j : f.mag b = f.infinity
    · by_cases s : f.negative a = f.negative b
      · simp [h,j,s]
      · simp [h,j,s,Ne.symm s]
    · simp [h,j,Ne.symm j]
    · simp [h,j,Ne.symm h]
    · exact False.elim (inf.elim (by first | exact h | exact j) (by first | exact j | exact h))
  split
  · next h => rw [h,ite_eq_left rfl,Nat.add_comm]
  · next h =>
    rw [ite_eq_right (Ne.symm h)]
    rcases Nat.lt_trichotomy (f.units (f.mag a)) (f.units (f.mag b)) with lt|eq|gt
    · rw [ite_eq_right (Nat.ne_of_lt lt),ite_eq_right (Nat.ne_of_gt lt),
        ite_eq_left lt,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt))]
    · rw [eq,ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right (Nat.ne_of_gt gt),ite_eq_right (Nat.ne_of_lt gt),
        ite_eq_left gt,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt))]

theorem product (f : FP) (a b : Nat) : f.binary 18 a b = f.binary 18 b a := by
  have sign : (f.negative a != f.negative b) = (f.negative b != f.negative a) := by
    cases f.negative a <;> cases f.negative b <;> rfl
  simp only [FP.binary,ite_eq_right (by decide : ¬21 ≤ 18),FP.mul,sign,or_comm,Nat.mul_comm]

-- LLVM can commute a single add or multiply. Neither reassociating
-- successive operations nor exchanging a selector's operands is allowed.
def Log.get (l : Log) (op : Operation) (f : FP) (x y : Expr) : Option Expr :=
  l.lookup op f x y <|> match op with
    | .arithmetic 16 _ | .arithmetic 18 _ => l.lookup op f y x
    | _ => none

theorem Log.read (env : l.Valid ρ) (ok : l.get op f x y = some z) :
    op.means f (x.eval ρ) (y.eval ρ) (z.eval ρ) := by
  unfold get at ok
  cases h : l.lookup op f x y with
  | none =>
    rw [h] at ok
    split at ok <;> try contradiction
    · rename_i i
      rw [Operation.means,commute]
      exact Log.found env ok
    · rename_i i
      rw [Operation.means,product]
      exact Log.found env ok
  | some v =>
    rw [h] at ok
    cases ok
    exact Log.found env h

def values (ρ : Inputs) (xs : List Expr) := xs.map (Expr.eval ρ)

def Log.sum (l : Log) (f : FP) (x : Expr) : List Expr → Option Expr
  | [] => some x
  | y::ys => do l.sum f (← l.get (.arithmetic 16 0) f x y) ys

theorem Log.fold (env : l.Valid ρ) (ok : l.sum f x xs = some z) :
    Structural.Numeric.Fold f (x.eval ρ) (values ρ xs) (z.eval ρ) := by
  induction xs generalizing x with
  | nil => cases ok; exact .nil
  | cons y ys ih =>
    obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp ok
    exact .cons (Log.read env a) (ih b)

inductive Data where
  | bits (x : Expr)
  | array (w : Nat) (xs : List Expr)
  | vector (f : FP) (xs : List Expr)
  | mask (f : FP) (k : Nat) (xs ys : List Expr)

def Data.eval (ρ : Inputs) : Data → Datum
  | .bits x => .word (x.eval ρ)
  | .array w xs => .owned w xs.length (sliceWord (values ρ xs))
  | .vector f xs => .lanes f (values ρ xs)
  | .mask f k xs ys => Simd.mask ((values ρ xs).zipWith (f.binary k) (values ρ ys))

abbrev Stack := BIR.Stack Data
def frame (ρ : Inputs) (s : BIR.Frame Data) : BIR.Frame Datum :=
  ⟨s.block,s.pc,fun j => (s.get j).map (Data.eval ρ)⟩
def suspended (ρ : Inputs) (s : BIR.Saved Data) : BIR.Saved Datum := ⟨s.id,frame ρ s.frame,s.dst⟩
def state (ρ : Inputs) (s : Stack) : BIR.Generic.State :=
  ⟨s.id,frame ρ s.frame,s.saved.map (suspended ρ)⟩

theorem written (s : Stack) (ρ d v k) :
    state ρ (s.write d v k) = (state ρ s).write d (v.eval ρ) k := by
  unfold state frame BIR.Stack.write BIR.Frame.write
  congr 2
  funext j
  by_cases a : j = d <;> by_cases b : some j = k <;> simp [a,b]

variable {s : Stack}

def load (s : Stack) (w : Nat) (r : BIR.Loc) : Option Expr := do
  let .bits x ← s.frame.get r | none
  Option.guard (fun x => decide (x.top < 2^w)) x

theorem loaded (ok : load s w r = some x) (ρ : Inputs) :
    (state ρ s).frame.get r = some (.word (x.eval ρ)) ∧ x.eval ρ < 2^w := by
  obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases v <;> try contradiction
  obtain ⟨rfl,lt⟩ := Option.guard_eq_some_iff.mp rest
  exact ⟨by simp [state,frame,h,Data.eval],Nat.lt_of_le_of_lt (Expr.bounded ..) (of_decide_eq_true lt)⟩

theorem number (ok : load s w (.reg r) = some x) (ρ : Inputs) :
    word (state ρ s) r = some (x.eval ρ) ∧ x.eval ρ < 2^w ∧
      operand (state ρ s) w r = some (x.eval ρ) := by
  obtain ⟨h,lt⟩ := loaded ok ρ
  have read : word (state ρ s) r = some (x.eval ρ) := by rw [word,h]; rfl
  exact ⟨read,lt,by simp [operand,read,lt,guard]⟩

def small (w : Nat) (xs : List Expr) := xs.all fun x => decide (x.top < 2^w)

theorem limits (ok : small w xs) (ρ : Inputs) : ∀ a ∈ values ρ xs, a < 2^w := by
  intro a mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  exact Nat.lt_of_le_of_lt (x.bounded ρ) (of_decide_eq_true (List.all_eq_true.mp ok _ h))

def collect (s : Stack) (w : Nat) : List Nat → Option (List Expr)
  | [] => some []
  | i::is => do return (← load s w (.reg i)) :: (← collect s w is)

theorem collected (ok : collect s w is = some xs) (ρ : Inputs) :
    arrayArgs (state ρ s) (some w) is = some ((Data.array w xs).eval ρ) := by
  have aux : ∀ {js ys}, collect s w js = some ys →
      gather (state ρ s) js = some ((values ρ ys).map Datum.word) ∧
      ((values ρ ys).map Datum.word).mapM Datum.asWord = some (values ρ ys) ∧
      (values ρ ys).all (· < 2^w) = true := by
    intro js
    induction js with
    | nil => intro ys h; cases h; exact ⟨rfl,rfl,rfl⟩
    | cons j js ih =>
      intro ys h
      obtain ⟨x,hx,t⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨us,hu,eq⟩ := Option.bind_eq_some_iff.mp t
      cases eq
      obtain ⟨read,lt⟩ := loaded hx ρ
      obtain ⟨g,m,v⟩ := ih hu
      simp only [gather] at g
      rw [show values ρ (x::us) = x.eval ρ :: values ρ us from rfl]
      simp only [gather,List.mapM_cons,read,g,List.map_cons,Datum.asWord,m,List.all_cons,
        decide_eq_true lt,v,Bool.and_self,bind,pure,Option.bind,and_self]
  obtain ⟨g,m,v⟩ := aux ok
  rw [arrayArgs,g,Option.bind_some,arrayData]
  simp only [m,guard,ite_eq_left v,bind,pure,Option.bind,Data.eval]
  rw [values,List.length_map]

end Oath.X64.LLVM.Calls
