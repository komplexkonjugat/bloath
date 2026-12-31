import Oath.Source.Scalar.Values

/- A local holds an immutable value, including both references of an
   application. Reassigning the slot leaves earlier references intact.
   Keep that sharing when comparing, counting and interpreting values. -/
namespace Oath.Source.Scalar.Value
set_option backward.match.sparseCases false

-- A BIR write and a source continuation construct separate roots with
-- shared operands. Check identity at each child, with an exact decision
-- on the remaining structure even when neither pointer matches.
def same (v w : Value) : Decidable (v = w) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) v w fun _ =>
    match v,w with
    | .app op a b,.app k x y =>
      if h : op = k then
        match same a x with
        | .isFalse ne => .isFalse fun eq => ne (app.inj eq).2.1
        | .isTrue l =>
          match same b y with
          | .isFalse ne => .isFalse fun eq => ne (app.inj eq).2.2
          | .isTrue r => .isTrue (by rw [h,l,r])
      else .isFalse fun eq => h (app.inj eq).1
    | _,_ => inferInstance
termination_by structural v

@[csimp] theorem same_eq : instDecidableEqValue = same := by
  funext v w
  exact Subsingleton.elim _ _

-- Count a reachable node once, including leaves. A hit skips the entire
-- subgraph. The caller only needs this traversal if the sum of the two
-- operand bounds would exceed the limit.
def collect (v : Value) (seen : List Value) : List Value :=
  if seen.any (fun w => decide (v = w)) then seen else
    match v with
    | .app _ a b => v :: b.collect (a.collect seen)
    | _ => v :: seen

variable {α : Type}

private abbrev Cache (f : Value → α) := (v : Value) → Option {a // a = f v}

-- Every cache entry carries its equation to the original tree reading.
-- A fresh traversal fixes the input environment and any path facts.
private def visit (f : Value → α) (step : Op → Value → Value → α → α → α)
    (law : ∀ op a b, step op a b (f a) (f b) = f (.app op a b))
    (v : Value) (c : Cache f) : {a // a = f v} × Cache f :=
  match c v with
  | some t => (t,c)
  | none =>
    match v with
    | .app op a b =>
      let (x,c) := visit f step law a c
      let (y,c) := visit f step law b c
      let t : {z // z = f (.app op a b)} := ⟨step op a b x.val y.val,by rw [x.property,y.property,law]⟩
      (t,fun w => if h : w = .app op a b then some (h.symm ▸ t) else c w)
    | u => (⟨f u,rfl⟩,c)
termination_by structural v

def shared (f : Value → α) (step : Op → Value → Value → α → α → α)
    (law : ∀ op a b, step op a b (f a) (f b) = f (.app op a b)) (v : Value) :=
  (visit f step law v (fun _ => none)).1.val

theorem shared_eq (f : Value → α) (step : Op → Value → Value → α → α → α)
    (law : ∀ op a b, step op a b (f a) (f b) = f (.app op a b)) :
    f = shared f step law := by
  funext v
  exact (visit f step law v (fun _ => none)).1.property.symm

def evalShared (x : Inputs) := shared (eval x)
  (fun op _ _ a b => ((op.run a b).toOption.getD 0) % 2^op.output.width) (fun _ _ _ => rfl)

@[csimp] theorem eval_shared : eval = evalShared := by
  funext x
  exact shared_eq ..

end Oath.Source.Scalar.Value
