import Oath.BIR.Generic.CallOps

/- A cut is obtained from a unique direct self edge. All other calls
   are followed through the linked code, in both successors of every
   branch. No depth, measure or callee summary comes from the producer. -/
namespace Oath.BIR.Generic.Recursion
open Scalar
set_option backward.match.sparseCases false

structure Cut where
  target : Nat
  slot : Nat
  param : Ty
  result : Ty

structure Plan where
  signature : Layout
  tables : Tables
  cut : Option Cut

def typeOf (ts : List V31.Kind) (i : Nat) : Option Ty := do
  match ← V31.nth ts i with
  | .tuple [a,b] =>
    guard (V31.nth ts a = some (.number ⟨64,true⟩) ∧ V31.nth ts b = some (.number ⟨64,true⟩))
    return .pair
  | k => Scalar.typeOf k

-- Blood collects one mutation row per callee before the final block
-- layout. Its order may differ from both block order and definition ids.
def targets (f : V31.Function) :=
  (f.blocks.flatMap fun b => b.rows.filterMap fun row =>
    match row.op with | .Call _ g _ => some g | _ => none).eraseDups

def signature (ts : List V31.Kind) (f : V31.Function) : Option Layout := do
  let rows := f.tail.muts.map Prod.fst
  guard (f.tail.clean && f.attrs.budget.isNone && f.returns && V31.orderedIds (targets f) rows)
  let params ← entryParams f fun i => (V31.nth ts i).bind Scalar.typeOf
  return ⟨f.id,← f.regs.mapM (typeOf ts),← typeOf ts f.result,params⟩

def selfEdge (f : V31.Function) := (targets f).contains f.id

def tables (m : V31.Module) : Option Tables :=
  m.frames.mapM fun f => do return (f.fn.id,← signature m.types f.fn)

def layout (m : V31.Module) (name : List Nat) : Option Plan := do
  guard (m.abi = .report ∧ m.usesArena = false ∧ m.usesProcess = false)
  guard (m.names.filter (fun n => n.1 == m.entry) = [(m.entry,name)])
  let tables ← tables m
  let entry ← tables.lookup m.entry
  guard (entry.result ≠ .pair)
  match m.frames.filter (fun f => selfEdge f.fn) with
  | [] => return ⟨entry,tables,none⟩
  | [frame] =>
    let l ← tables.lookup frame.fn.id
    let [(slot,t)] := l.params | none
    guard (8 ≤ t.width ∧ (8 ≤ l.result.width ∨ l.result = .pair))
    return ⟨entry,tables,some ⟨frame.fn.id,slot,t,l.result⟩⟩
  | _ => none

def initial (l : Layout) : Store := ⟨l.entry,mapFrame Item.scalar (Scalar.initial l),[]⟩

def singleton (slot : Nat) (v : α) := fun j => if j = Loc.slot slot then some v else none

def formal (c : Cut) : Store :=
  ⟨c.target,⟨0,0,singleton c.slot (.scalar (.num c.param (.input 0)))⟩,[]⟩

def pushFrame (s : Store) (dst g : Nat) (get : Cells) : Store :=
  ⟨g,⟨0,0,get⟩,⟨s.id,s.frame,dst⟩::s.saved⟩

def actual (c : Cut) (s : Store) : List Binding → Option Num
  | [a] => if a.slot = c.slot ∧ a.path = [] ∧ a.type = .leaf (.word c.param.width)
      then num s c.param a.src else none
  | [] | _::_::_ => none

def output (ty : Ty) : Item → Option (Num × Num)
  | .scalar (.num t a) => if t = ty ∧ ty ≠ .pair then some (a,.lit 0) else none
  | .pair a b => if ty = .pair then some (a,b) else none
  | .scalar (.bit _) => none

-- A scalar entry may finish in a helper or after resuming a call.
-- Recursive cut payloads retain the existing numeric and pair rules.
abbrev Output := Return Pred (Num × Num)

def Output.first : Output → Scalar.Output
  | .num (a,_) => .num a
  | .bit b => .bit b

def Output.second : Output → Num
  | .num (_,b) => b
  | .bit _ => .lit 0

def returned (ty : Ty) (v : Item) : Option Output :=
  if ty = .bool then
    match v with
    | .scalar (.bit b) => some (.bit b)
    | _ => none
  else Return.num <$> output ty v

structure Edge where
  target : Nat
  dst : Nat
  origin : Origin
  arg : Num

abbrev Path := Certificate Pred (Num × Num) Edge

def check (k : Site) : Option Pred → Path → Path
  | none,t => t
  | some g,t => .guard k g t

def walk (p : Code) (ls : Tables) (cut : Option Cut) (inner : Bool) (ty : Ty) :
    Nat → Nat → Store → Option (Path × Nat)
  | 0,_,_ | _,0,_ => none
  | depth+1,budget+1,s => do
    let (next,o) ← step p ls s
    let k := site s
    match next with
    | .advance u g =>
      let (t,left) ← walk p ls cut inner ty depth budget u
      return (check k g t,left)
    | .fork c y n =>
      let (yes,left) ← walk p ls cut inner ty depth budget (s.goto y)
      let (no,rest) ← walk p ls cut inner ty depth left (s.goto n)
      return (.branch k c yes no,rest)
    | .ret v =>
      match s.saved with
      | [] => return (.returned k (← returned ty v),budget)
      | f::rest => walk p ls cut inner ty depth budget (f.resume rest v)
    | .trap kind => return (.trap k kind o (!inner && s.saved.isEmpty),budget)
    | .direct d width g args =>
      match cut.filter (fun c => c.target == g) with
      | some c =>
        guard (width = c.result.width ∧ (inner = true → s.id = g) ∧
          (s.id ≠ g → s.saved.all (fun f => f.id != g) = true))
        let a ← actual c s args
        let (t,left) ← walk p ls cut inner ty depth budget (bindResult c.result s d)
        return (.enter k ⟨g,d,o,a⟩ t,left)
      | none =>
        guard (s.id ≠ g ∧ s.saved.all (fun f => f.id != g) = true)
        walk p ls cut inner ty depth budget (pushFrame s d g (← bind s.frame args))

inductive Reply where
  | ok (a b : Nat)
  | denied
  | fault
  deriving DecidableEq

def Reply.observe : Reply → Scalar.Answer
  | .ok a _ => .returned a
  | .denied => .denied
  | .fault => .fault

def observe (mode : Mode) (pair : Bool) (x : Inputs) (more : Nat → Reply) : Path → Reply
  | .returned _ v => .ok ((Output.first v).eval x) ((Output.second v).eval x)
  | .trap _ k _ entry => if mode = .contract ∧ entry ∧ k = 4 then .denied else .fault
  | .guard _ c t => if c.eval x then observe mode pair x more t else .fault
  | .branch _ c t f => if c.eval x then observe mode pair x more t else observe mode pair x more f
  | .enter _ e t =>
    match more (e.arg.eval x) with
    | .ok a b => observe mode pair (extend a (if pair then b else 0) x) more t
    | .denied | .fault => .fault
  | .resume .. => .fault

def recur (mode : Mode) (pair : Bool) (body : Path) : Nat → Nat → Reply
  | 0,_ => .fault
  | k+1,n => observe mode pair (fun _ => n) (recur mode pair body k) body

structure Body where
  pair : Bool
  entry : Path
  step : Path

def Body.run (b : Body) (mode : Mode) (x : Inputs) (k : Nat) : Scalar.Answer :=
  (observe mode b.pair x (recur mode b.pair b.step k) b.entry).observe

def calls : Path → Bool
  | .enter .. => true
  | .branch _ _ t f => calls t || calls f
  | .guard _ _ t => calls t
  | _ => false

def reconstruct (m : V31.Module) (plan : Plan) (budget : Nat) : Option Body := do
  let c ← plan.cut
  let (t,left) ← walk m.image.code plan.tables (some c) false plan.signature.result
    budget budget (initial plan.signature)
  let (body,_) ← walk m.image.code plan.tables (some c) true c.result budget left (formal c)
  guard (calls t && calls body && !isPair plan.signature.result)
  return ⟨isPair c.result,t,body⟩

structure Link where
  image : V31.Module
  plan : Plan
  body : Body

def recover (wire name : List Nat) (budget : Nat) : Option Link := do
  let m ← V31.decodeModule wire
  let plan ← layout m name
  return ⟨m,plan,← reconstruct m plan budget⟩

theorem linked (ok : (recover wire name budget).any test = true) :
    ∃ p plan b, V31.decodeModule wire = some p ∧ layout p name = some plan ∧
      reconstruct p plan budget = some b ∧ test ⟨p,plan,b⟩ = true := by
  cases r : recover wire name budget with
  | none => rw [r] at ok; contradiction
  | some a =>
    rw [r] at ok
    obtain ⟨p,dec,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨plan,sig,r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨b,walk,eq⟩ := Option.bind_eq_some_iff.mp r
    cases eq
    exact ⟨p,plan,b,dec,sig,walk,ok⟩

end Oath.BIR.Generic.Recursion
