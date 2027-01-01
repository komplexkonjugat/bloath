import Oath.Source.Compose.Steps

/- Reconstruct the reading, numbered source terms and entry from the
   consumer's selection. Only the original complete link supplies layout
   and instruction coordinates. No hint chooses a weaker judgement. -/
namespace Oath.Source.Compose
open BIR.Generic.V31 (Module decodeModule)
set_option backward.match.sparseCases false

inductive Family where
  | scalar | control | aggregate | numeric
  deriving DecidableEq, Repr

structure Functions where
  db : Control.Program
  layouts : Control.Tables
  fn : Symbol
  body : Control.Function

def Functions.context (d : Functions) (m : Module) : Control.Context :=
  ⟨m.image.code,d.db,d.layouts⟩

def functions (s : Selection) (m : Module) : Option Functions := do
  let db ← Control.source s
  let ls ← Control.tables s db m
  let f ← db.lookup s.entry
  let l ← ls.lookup s.entry
  guard (l.layout.entry = m.entry)
  return ⟨db,ls,s.entry,f⟩

-- A scalar reading gives a total evaluator. Its outcome datatype
-- records the fault kind only. Also check the numbered control flow
-- for the physical fault origin and denial attribution.
inductive Plan where
  | scalar (f : Scalar.Function) (l : Scalar.Layout) (d : Functions)
  | control (d : Functions)
  | aggregate (ls : Aggregate.Tables) (arity : Nat) (t : Aggregate.Flow)
  | numeric (f : Numeric.Function) (l : Numeric.Layout)
  | indexed (l : Indexed.Lowering)

inductive Route where
  | scalar | control | aggregate | numeric | integer | mixed
  deriving DecidableEq, Repr

def Route.family : Route → Family
  | .scalar => .scalar
  | .control | .integer => .control
  | .aggregate | .mixed => .aggregate
  | .numeric => .numeric

def recover (s : Selection) (m : Module) : Route → Option Plan
  | .scalar => do
    let f ← Scalar.source s
    return .scalar f (← Scalar.layout s f m) (← functions s m)
  | .control => return .control (← functions s m)
  | .aggregate => do
    let r ← Aggregate.elaborateSource s
    let ls ← Aggregate.tables s r.program m
    let db ← Aggregate.source s r.program ls.layouts.names
    let f ← db.lookup s.entry
    return .aggregate ls f.params (Aggregate.startFlow db ls.callees f)
  | .numeric => do
    let f ← Numeric.source s
    return .numeric f (← Numeric.layout s f m)
  | .integer => return .indexed (← Indexed.integer s m)
  | .mixed => return .indexed (← Indexed.mixed s m)

def validates (m : Module) : Plan → Bool
  | .scalar f l d => Scalar.validates m.image.code l f && Control.validates (d.context m)
  | .control d => Control.validates (d.context m)
  | .aggregate ls arity t => Aggregate.validates (ls.context m) m.entry arity t
  | .numeric f l => Numeric.validates m.image.code l f
  | .indexed l => Indexed.validates (l.layout m) m.entry l.arity l.body

def routes : List Route := [.scalar,.control,.aggregate,.numeric,.integer,.mixed]

def checkSourceModule (s : Selection) (m : Module) : Bool :=
  routes.any fun r => (recover s m r).any (validates m)

def check (s : Selection) (wire : Bytes) := (decodeModule wire).any (checkSourceModule s)

-- The empty evidence language is deliberate. Even an ignored suffix
-- would open an extra channel not fixed by the consumer's selection.
def stage : Ground.Check Selection Bytes Bytes :=
  fun s wire hint => hint.isEmpty && check s wire

theorem hidden (s wire b rest) : stage s wire (b::rest) = false := rfl

theorem accepted : Ground.Accepted stage s wire ↔ check s wire = true := by
  constructor
  · rintro ⟨hint,h⟩
    exact (Bool.and_eq_true_iff.mp h).2
  · exact fun h => ⟨[],h⟩

def Binds (s : Selection) (m : Module) (plan : Plan) :=
  ∃ r, recover s m r = some plan

theorem checked (ok : check s wire = true) :
    ∃ m plan, decodeModule wire = some m ∧ Binds s m plan ∧ validates m plan = true := by
  obtain ⟨m,decode,pass⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨r,_,route⟩ := List.any_eq_true.mp pass
  obtain ⟨plan,found,yes⟩ := (Option.any_eq_true ..).mp route
  exact ⟨m,plan,decode,⟨r,found⟩,yes⟩

-- Do not infer the entry by looking at the first successful walk.
theorem functions_entry (ok : functions s m = some d) :
    ∃ l, Control.Admitted (d.context m) ⟨d.fn,d.body,l⟩ ∧ l.layout.entry = m.entry := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨l,ls,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,eq,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  exact ⟨l,⟨body,ls⟩,Aggregate.guarded eq⟩

end Oath.Source.Compose
