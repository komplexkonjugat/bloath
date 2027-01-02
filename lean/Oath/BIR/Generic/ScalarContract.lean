import Oath.BIR.Generic.ScalarExecution

/- A consumer specifies typed clauses, never a path. A precondition
   that fails to evaluate is a fault, even on an excluded input. -/
namespace Oath.BIR.Generic.Loops
open Scalar

def FirstHit (n : Nat) (x : Inputs) (i : Nat) :=
  i ≤ n ∧ (∀ j, j < i → x j = 0) ∧ (i < n → 0 < x i)

end Oath.BIR.Generic.Loops

namespace Oath.BIR.Generic.Scalar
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

def Promise.holds (x : Inputs) (n : Nat) : Promise → Prop
  | .any => True
  | .predicate c => c.eval (fun | 0 => n | i+1 => x i) = some true
  | .mean => Mean (x 0) (x 1) n
  | .firstHit size none => Loops.FirstHit size x n
  | .firstHit size (some c) =>
    Loops.FirstHit size x n ∧ c.eval (fun | 0 => n | i+1 => x i) = some true

structure Contract where
  name : List Nat
  params : List Ty
  result : Ty
  pre : Clause
  post : Promise
  witness : List Nat
  wide : Bool := false

namespace Contract
variable (c : Contract)

def sharedWidth := match c.params with
  | [a,b] => if a = b then a.width else 0
  | _ => 0

def shape (l : Layout) :=
  l.params.map Prod.snd = c.params ∧ l.result = c.result ∧
  c.post.interface c.params c.result = true ∧
  l.regs.all (· != .i64) = true

instance (l : Layout) : Decidable (c.shape l) := by unfold shape; infer_instance

def inScope := c.pre.scoped c.params.length c.wide && c.post.scoped c.params.length c.wide &&
  witnessOk c.params c.witness && (c.wide || c.witness.all (· ≤ 64))

def path (a : Link) := c.pre.guard (position a.signature (initial a.signature)) a.path

def Returns (p : V31.Module) (l : Layout) (x : Inputs) :=
  ∃ n, Execution p.image.code (start l x .contract) (.returned (.word n)) ∧ c.post.holds x n

structure Point (c : Contract) (p : V31.Module) (l : Layout) (x : Inputs) : Prop where
  defined : c.pre.defined.eval x = true
  returns : c.pre.eval x = some true → c.Returns p l x
  denied : c.pre.eval x = some false ↔ Execution p.image.code (start l x .contract) .denied

structure Adequate (c : Contract) (p : V31.Module) (l : Layout) : Prop where
  signature : c.shape l
  point : ∀ x, Represents c.params x → c.Point p l x
  admitted : Represents c.params (values c.witness) ∧ c.pre.eval (values c.witness) = some true ∧
    c.Returns p l (values c.witness)

theorem Point.total {c : Contract} (h : c.Point p l x) :
    Total p.image.code (start l x .contract) := by
  cases v : c.pre.value.eval x with
  | false => exact ⟨_,h.denied.mp (by rw [Clause.eval,ite_eq_left h.defined,v]),trivial⟩
  | true =>
    obtain ⟨_,fin,_⟩ := h.returns (by rw [Clause.eval,ite_eq_left h.defined,v])
    exact ⟨_,fin,trivial⟩

end Contract

namespace Bounded

def path (a : Link) : Path :=
  .guard (position a.signature (initial a.signature)) (.fits .i64 (.input 0)) a.path

def shape (l : Layout) := l.params.map Prod.snd = [.i64] ∧ l.result = .i64
instance (l : Layout) : Decidable (shape l) := by unfold shape; infer_instance

def Returns (p : V31.Module) (l : Layout) (n v : Nat) :=
  n < 2^63 ∧ Execution p.image.code (start l (inputs n) .frozen) (.returned (.word v))

end Bounded
end Oath.BIR.Generic.Scalar
