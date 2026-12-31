import OathKernel.BIR.Partition

/- The exported Base sequent is independent of every candidate. A Pair
   imports Base and proves totality and equality of the two observation
   columns. Columns are interned by literal syntax, including every failed
   entry. Distinct columns receive distinct universally free variables.
   The proof suffix cannot supply column identities, grants or role keys. -/
namespace OathKernel.BIR
set_option backward.match.sparseCases false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Base where
  total : Bool
  external : Bool

structure Pair where
  total : Bool
  low : Bool
  high : Bool

def Base.nodes (b : Base) : List Row :=
  [{op:=0},{op:=2},{op:=7},{op:=9,a:=if b.total then 0 else 1},
   {op:=15,a:=1},{op:=10,a:=3,b:=if b.external then 4 else 2}]

def Base.rows (b : Base) : List Row :=
  let goal : Row := {op:=17,a:=2,b:=5,c:=1}
  b.nodes ++ (if b.external then [{op:=16,a:=4,b:=1},goal] else [goal])

def Base.part (b : Base) : Bytes :=
  [0,0,1,0,low b.rows.length,0,6,0,low b.external.toNat,0] ++
    statement b.rows ++ (if b.external then [0,0,0] else [0])

def Pair.rows (q : Pair) (b : Base) : List Row :=
  let l := if q.low then 8 else 10
  let h := if q.high then 9 else 11
  b.nodes ++
    [{op:=2,a:=1,b:=1},{op:=9,a:=if q.total then 0 else 1},
     {op:=1},{op:=1,a:=1},{op:=1,a:=2},{op:=1,a:=3},
     {op:=9,a:=8,b:=l},{op:=9,a:=9,b:=h},{op:=2,a:=8,b:=9},{op:=2,a:=l,b:=h},
     {op:=9,a:=14,b:=15},{op:=10,a:=7,b:=16},{op:=10,a:=5,b:=17},
     {op:=16,a:=5,b:=1},{op:=17,a:=2,b:=18,c:=6}]

def Pair.part (q : Pair) (b : Base) : Bytes :=
  [1,0,1,0,0,0,21,0,19,0,1,0] ++ statement (q.rows b) ++
    [63,0,0] ++ (List.range 6).flatMap (fun i => [OathKernel.low i,0,0,0]) ++ [1,0]

def base (k : BaseKey) (s : Side) : Base := ⟨(image k s).total,k.provider.isSome⟩

def pair (k : BaseKey) (p : Plan) : Pair :=
  let a := image k p.reference
  let b := image k p.implementation
  ⟨b.total,decide (a.low = b.low),decide (a.high = b.high)⟩

def Role.paired : Role → Bool
  | .pair _ => true
  | _ => false

-- The two closed identity terms are fork(nil,nil) and fork(one,one).
-- Retain their full literal referents alongside the pin, including the
-- role, exact ordered links and provider policy. A point uses only Base.
structure Binding where
  frame : Nat
  identity : Nat
  statement : Nat
  referent : Subject
  deriving DecidableEq

def bindings (r : Review) : List Binding :=
  let first : Binding := ⟨0,1,5,Review.subject ⟨r.key,.base⟩⟩
  if r.role.paired then [first,⟨1,6,18,r.subject⟩] else [first]

structure Quotation where
  base : Base
  pair : Option Pair
  roles : List Binding

def quote (r : Review) (p : Plan) : Quotation :=
  ⟨base r.key p.reference,if r.role.paired then some (pair r.key p) else none,bindings r⟩

def Quotation.pin (q : Quotation) : Bytes :=
  match q.pair with
  | none => [71,3,1,0] ++ q.base.part
  | some a => [71,3,2,0] ++ q.base.part ++ a.part q.base

def Quotation.root (q : Quotation) :=
  match q.pair with
  | none => q.base.rows
  | some a => a.rows q.base

def Quotation.frames (q : Quotation) : List GraphCheck.Frame :=
  let f : GraphCheck.Frame := ⟨q.base.rows,(List.range 6).toArray,
    if q.base.external then #[0] else #[]⟩
  match q.pair with
  | none => [f]
  | some a => [f,⟨a.rows q.base,(List.range 19).toArray,#[1]⟩]

-- Replay the entire public layout, including the source port, module
-- order, all local-to-global dictionary assignments and the last request.
def Quotation.matches (q : Quotation) (plan : GraphCheck.Plan) :=
  decide (GraphCheck.flatten plan.parts = q.frames ∧
    (plan.parts.map (fun p => (p.deps,p.frames.length))) =
      if q.pair.isSome then [([],1),([0],1)] else [([],1)])

def Quotation.Valid (q : Quotation) :=
  GraphCheck.bounded q.root && ((GraphCheck.layout q.pin).any q.matches)

theorem quote_exact {q : Quotation} (ok : q.Valid = true) :
    Small q.root ∧ ∃ plan, GraphCheck.layout q.pin = some plan ∧
      GraphCheck.flatten plan.parts = q.frames ∧
      (plan.parts.map (fun p => (p.deps,p.frames.length))) =
        if q.pair.isSome then [([],1),([0],1)] else [([],1)] := by
  obtain ⟨fit,layout⟩ := Bool.and_eq_true_iff.mp ok
  cases eq : GraphCheck.layout q.pin with
  | none => rw [eq] at layout; contradiction
  | some p =>
    rw [eq] at layout
    exact ⟨GraphCheck.bounded_iff.mp fit,p,rfl,of_decide_eq_true layout⟩

-- A separating valuation for the four column keys. The same canonical
-- input word is present on every branch, including the symbolic interval.
def bits (n : Nat) : Nat → Tree
  | 0 => .nil
  | i+1 => .fork (if n / 2^i % 2 = 0 then .nil else .fork .nil .nil) (bits n i)

def env (x : Nat) : Env := plain fun i =>
  .fork (if i < 2 then .nil else .fork .nil .nil) (bits x 64)

def Premise (rs : List Row) (η : Relations) (ρ : Env) :=
  (semantics rs η (rs.getLast?.getD {op:=0}).a ρ).2

def Conclusion (rs : List Row) (η : Relations) (ρ : Env) :=
  (semantics rs η (rs.getLast?.getD {op:=0}).b ρ).2

theorem base_premise (b : Base) (η : Relations) (ρ : Env) : Premise b.rows η ρ := by
  cases b with
  | mk total external => cases external <;> exact True.intro

theorem base_read (b : Base) (ok : Conclusion b.rows η ρ) : b.total = true := by
  cases b with
  | mk total external =>
    cases total
    · cases external <;> exact (Tree.noConfusion (show Tree.fork .nil .nil = .nil from ok.1))
    rfl

theorem pair_premise (b : Base) (a : Pair) (η : Relations) (ρ : Env) :
    Premise (a.rows b) η ρ := True.intro

def column (x i : Nat) := (env x).1 i

theorem pair_read (b : Base) (a : Pair) (ok : Conclusion (a.rows b) η (env x)) :
    b.total = true ∧ a.total = true ∧ a.low = true ∧ a.high = true := by
  have pairEq : Tree.fork (column x 0) (column x 1) =
      .fork (if a.low then column x 0 else column x 2)
        (if a.high then column x 1 else column x 3) := by
    cases a with
    | mk total lo hi => cases lo <;> cases hi <;> exact ok.2.2
  obtain ⟨lo,hi⟩ := Tree.fork.inj pairEq
  refine ⟨?_,?_,?_,?_⟩
  · cases b with
    | mk total external =>
      cases total
      · exact Tree.noConfusion (show Tree.fork .nil .nil = .nil from ok.1.1)
      rfl
  · cases a with
    | mk total low high =>
      cases total
      · exact Tree.noConfusion (show Tree.fork .nil .nil = .nil from ok.2.1)
      rfl
  · cases flag : a.low
    · rw [flag] at lo
      exact Tree.noConfusion (show Tree.nil = .fork .nil .nil from (Tree.fork.inj lo).1)
    rfl
  cases flag : a.high
  · rw [flag] at hi
    exact Tree.noConfusion (show Tree.nil = .fork .nil .nil from (Tree.fork.inj hi).1)
  rfl

theorem quote_premise (r : Review) (p : Plan) (η : Relations) (ρ : Env) :
    Premise (quote r p).root η ρ := by
  unfold Quotation.root
  split
  · exact base_premise ..
  exact pair_premise ..

def ClaimAt (r : Review) (p : Plan) (x : Nat) :=
  TotalAt r p x ∧ (r.role.paired = true → EqualAt r p x)

theorem quote_adequate (h : Derived r actual p) (req : Required r x)
    (ok : Conclusion (quote r p).root η (env x)) : ClaimAt r p x := by
  unfold Quotation.root quote at ok
  dsimp only at ok
  by_cases paired : r.role.paired = true
  · rw [ite_eq_left paired] at ok
    dsimp only at ok
    obtain ⟨ready,_,lo,hi⟩ := pair_read _ _ ok
    have same : image r.key p.reference = image r.key p.implementation := by
      have a : (image r.key p.reference).low = (image r.key p.implementation).low := of_decide_eq_true lo
      have b : (image r.key p.reference).high = (image r.key p.implementation).high := of_decide_eq_true hi
      exact Image.mk.injEq .. |>.mpr ⟨a,b⟩
    exact ⟨image_total h req h.left ready,fun _ => image_agree h req ready same⟩
  rw [ite_eq_right paired] at ok
  dsimp only at ok
  exact ⟨image_total h req h.left (base_read _ ok),fun eq => (paired eq).elim⟩

end OathKernel.BIR
