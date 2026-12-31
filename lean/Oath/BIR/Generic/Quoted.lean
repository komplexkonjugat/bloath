import Oath.Syntax

/- Keep the input DAG shared while building the term that the binder
   pass inspects. A cache entry includes an erased equality to the
   ordinary recursive quotation of exactly this expression. -/
namespace Oath.BIR.Generic.Quoted
variable {α : Type}

-- A comparison can stop at an unequal field or a pointer-equal subtree.
-- Delay the next comparison: evaluating both children eagerly would still
-- unfold an entire diamond when the two left operands already differ.
@[inline] def nextField {p q : Prop} (first : Decidable p) (next : Unit → Decidable q) : Decidable (p ∧ q) :=
  match first with
  | .isFalse h => .isFalse fun e => h e.1
  | .isTrue h => @decidable_of_iff _ q ⟨And.intro h,And.right⟩ (next ())

@[inline] def binaryEq {β γ : Type} {f : α → β → γ} {a c : α} {b d : β}
    (inj : f a b = f c d → a = c ∧ b = d)
    (left : Decidable (a = c)) (right : Unit → Decidable (b = d)) : Decidable (f a b = f c d) :=
  @decidable_of_iff _ _ ⟨by rintro ⟨rfl,rfl⟩; rfl,inj⟩ (nextField left right)

abbrev Cache (code : α → Term) := (a : α) → Option {t // t = code a}

abbrev Result (code : α → Term) (a : α) := {t // t = code a} × Cache code

abbrev Build (code : α → Term) (a : α) := Cache code → Result code a

@[inline] def save (eq : DecidableEq α) (a : α) (k : Build code a) : Build code a := fun cache =>
  match cache a with
  | some t => (t,cache)
  | none =>
    let (t,next) := k cache
    (t,fun b => if h : b = a then some (h.symm ▸ t) else next b)

def unary (f : Term → Term) (u : Build code a) (ok : f (code a) = code t) : Build code t :=
  fun cache =>
    let (x,next) := u cache
    (⟨f x.val,by rw [x.property,ok]⟩,next)

def combine (f : Term → Term → Term) (u : Build code a) (v : Build code b)
    (ok : f (code a) (code b) = code t) : Build code t := fun cache =>
  let (x,next) := u cache
  let (y,last) := v next
  (⟨f x.val y.val,by rw [x.property,y.property,ok]⟩,last)

end Oath.BIR.Generic.Quoted
