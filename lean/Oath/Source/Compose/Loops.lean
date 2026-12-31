import Oath.Source.Compose.Inference

namespace Oath.Source.Compose.Indexed
open Aggregate
open Bounds (Ledger Claim known)
open BIR.Generic.Safety (Interval)
set_option backward.match.sparseCases false

abbrev Ranges := List (Nat × Interval)
abbrev Pins := List (Nat × Nat)

-- A fresh induction variable can grow. Preserve only nonnegativity
-- and strict positivity when appropriate. For an enclosing variable
-- propose its current interval, including a guard just crossed. These
-- are guesses: the very same check runs on entry and every continue.
def suggest (env : Env) (fs : Ledger) : Ranges :=
  env.filterMap fun (cell,v) => do
    let i ← known fs v
    match v with
    | .input _ => return (cell,i)
    | _ =>
      guard (i.hi < 2^63)
      return (cell,⟨min 1 i.lo,2^63-1⟩)

def ledger (rs : Ranges) : Ledger :=
  rs.map fun (cell,i) => .range (.input cell) i

def maintains (env : Env) (fs : Ledger) (rs : Ranges) : Bool :=
  rs.all fun (cell,i) =>
    (env.lookup cell).any fun v => (known fs v).any fun j => j.within i

theorem maintains_sound (ok : maintains env fs rs = true) (h : Bounds.Sound x fs) :
    Bounds.Sound (substitute x env) (ledger rs) := by
  intro f mem
  obtain ⟨⟨cell,i⟩,atCell,rfl⟩ := List.mem_map.mp mem
  obtain ⟨v,read,range⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp ok _ atCell)
  obtain ⟨_,found,le⟩ := (Option.any_eq_true ..).mp range
  intro n ev
  simp only [Value.eval,substitute,read] at ev
  exact Interval.weaken (Bounds.known_sound h found n ev) le

-- Source cell numbers and physical slots need not coincide. In
-- particular, for cursors and upper limits the slots are anonymous.
def rangePins (code : BIR.Generic.Code) (fn block label : Nat) (env : Env) : Option Pins := do
  let (limit,_)::(cursor,_)::_ := env | none
  let slotAt : Nat → Option Nat := fun pc => do
    let inst ← BIR.Generic.fetch code ⟨fn,block,pc⟩
    guard (inst.origin == some label)
    let .copy _ (.slot slot) false := inst.action | none
    return slot
  return [(← slotAt 0,cursor),(← slotAt 1,limit)]

def suggestPins (slots : Nat) (s : Store) (env : Env) (first : Pins) : Option Pins := do
  let mut free := (List.range slots).filter fun i => (first.lookup i).isNone
  let mut pins := first
  for (cell,v) in (env.drop first.length).reverse do
    let slot ← free.find? fun i => s.get (.slot i) == some v
    free := free.erase slot
    pins := (slot,cell)::pins
  return pins

def bindings (s : Store) (env : Env) (pins : Pins) :=
  pins.all fun (slot,cell) => (env.lookup cell).any fun v => decide (s.get (.slot slot) = some v)

def fresh (pins : Pins) : BIR.Loc → Option Value
  | .reg _ => none
  | .slot i => (pins.lookup i).map Value.input

theorem transfer (h : Fits x s vs) (ok : bindings s env pins = true) (b : Nat) :
    Fits (substitute x env) ⟨b,0,fresh pins⟩ vs := by
  intro i a read
  cases i with
  | reg => contradiction
  | slot i =>
    obtain ⟨cell,lookup,rfl⟩ := Option.map_eq_some_iff.mp read
    rw [List.lookup_eq_findSome?] at lookup
    obtain ⟨⟨j,l⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some lookup
    dsimp only at hit
    split at hit <;> try contradiction
    next eq =>
      cases Nat.eq_of_beq_eq_true eq; cases hit
      obtain ⟨v,get,hit⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp ok _ mem)
      simp only [Value.eval,substitute,get]
      exact h (of_decide_eq_true hit)

structure Head where
  fn : Nat
  label : Nat
  block : Nat
  pins : Pins
  ranges : Ranges
  body : Aggregate.Flow

abbrev Headers := List Head
def Head.store (h : Head) : Store := ⟨h.block,0,fresh h.pins⟩
def heads (hs : Headers) : Loops := hs.map fun h => (h.label,h.body)

def find (label : Nat) : Headers → Option (Head × Headers)
  | [] => none
  | h::hs => if h.label = label then some (h,hs) else find label hs

structure Layout where
  ctx : Aggregate.Context
  slots : Nat

abbrev Visit := Nat → Headers → Store → Saved → Ledger → Aggregate.Flow → Bool

def jumpTo (q : Layout) (go : Visit) (fn : Nat) (hs : Headers) (s : Store) (ss : Saved)
    (fs : Ledger) (t : Aggregate.Flow) (j : Nat) : Bool :=
  let skip := fun _ : Unit => go fn hs (s.goto j) ss fs t
  match t with
  | .loop label env body =>
    if Control.setup q.ctx.code fn j then skip () else
    let first := (rangePins q.ctx.code fn j label env).getD []
    match suggestPins q.slots s env first with
    | none => false
    | some ps =>
      if ss.isEmpty ∧ bindings s env ps = true then
        [suggest env fs,[]].any fun rs =>
          let h : Head := ⟨fn,label,j,ps,rs,body ()⟩
          maintains env fs rs && go fn (h::hs) h.store [] (ledger rs) h.body
      else false
  | .again l env =>
    match find l hs with
    | none => false
    | some (h,_) =>
      if j = h.block then
        decide (fn = h.fn ∧ ss.isEmpty) && bindings s env h.pins && maintains env fs h.ranges
      else skip ()
  | .perform .. | .test .. | .switch .. | .borrow .. | .drop .. | .enter .. |
    .leave .. | .ret .. | .fail .. | .outside => skip ()

-- A short-circuit join can retest a materialized Boolean. In a
-- contracted leaf, the caller may already have tested the requirement.
def forced (fs : Ledger) (v : Value) (b : Bool) :=
  decide (v = .word b.toNat ∨ Claim.test v b ∈ fs)

theorem forced_sound (h : Bounds.Sound x fs) (ok : forced fs v b = true) :
    v.eval x = .word b.toNat := by
  rcases of_decide_eq_true ok with rfl|mem
  · rfl
  · exact h _ mem

def acceptRow (q : Layout) (go : Visit) (fn : Nat) (hs : Headers) (s : Store)
    (ss : Saved) (fs : Ledger) (t : Aggregate.Flow) (origin : BIR.Origin) : Aggregate.Candidate → Bool
  | .literal d n => go fn hs (s.write (.reg d) (.word n)) ss fs t
  | .copy d a take =>
    match s.get a with
    | none => false
    | some v => go fn hs (s.write d v (if take then some a else none)) ss fs t
  | .jump j => jumpTo q go fn hs s ss fs t j
  | .branch c y n =>
    match t with
    | .test v yes no =>
      if s.get (.reg c) = some v then
        (forced fs v false || go fn hs (s.goto y) ss (Bounds.assumeTest fs v true) (yes ())) &&
        (forced fs v true || go fn hs (s.goto n) ss (Bounds.assumeTest fs v false) (no ()))
      else false
    | .perform .. | .switch .. | .loop .. | .again .. | .borrow .. | .drop .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside =>
      if s.get (.reg c) = some (.word 1) then go fn hs (s.goto y) ss fs t
      else if s.get (.reg c) = some (.word 0) then go fn hs (s.goto n) ss fs t
      else false
  | .call d w g bs _ =>
    match t with
    | .enter o f width args body =>
      if origin = some o ∧ g = f ∧ w = width ∧ agrees s 0 args bs = true then
        go f hs (argStore args) (⟨fn,s,d⟩::ss) fs (body ())
      else false
    | .perform .. | .test .. | .switch .. | .loop .. | .again .. | .borrow .. |
      .drop .. | .leave .. | .ret .. | .fail .. | .outside => false
  | .ret r =>
    match t,ss with
    | .ret v,[] => decide (s.get (.reg r) = some v)
    | .leave v next,a::rest =>
      if s.get (.reg r) = some v then go a.id hs (a.frame.write (.reg a.dst) v) rest fs (next ())
      else false
    | .ret ..,_::_ | .leave ..,[] | .perform ..,_ | .test ..,_ | .switch ..,_ | .loop ..,_ |
      .again ..,_ | .borrow ..,_ | .drop ..,_ | .enter ..,_ | .fail ..,_ | .outside,_ => false
  | .trap k =>
    match t with
    | .fail j o => decide (k = j ∧ origin = o ∧ (k = 3 ∨ k = 5 ∨ k = 8 ∨ (k = 4 ∧ ss.isEmpty)))
    | .perform .. | .test .. | .switch .. | .loop .. | .again .. | .borrow .. |
      .drop .. | .enter .. | .leave .. | .ret .. | .outside => false
  | .operation op r =>
    match t with
    | .perform o k args next root =>
      if op = k ∧ origin = some o ∧ addressed q.ctx fn r root = true ∧
          (r.inputs op).map s.get = args.map some ∧
          (r.inferred = false ∨ Bounds.justified fs op args = true) then
        go fn hs (s.write (r.output op) (apply op args)) ss (Bounds.record fs op args) (next ())
      else false
    | .test .. | .switch .. | .loop .. | .again .. | .borrow .. | .drop .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside => false
  | .switch .. | .borrow .. | .drop .. => false

def walk (q : Layout) : Nat → Visit
  | 0 => fun _ _ _ _ _ _ => false
  | k+1 => fun fn hs s ss fs t =>
    match BIR.Generic.fetch q.ctx.code ⟨fn,s.block,s.pc⟩ with
    | none => false
    | some i =>
      match propose t i.action with
      | none => false
      | some a =>
        if i.action = a.action ∧ i.action.floating = false then
          acceptRow q (walk q k) fn hs s ss fs t i.origin a
        else false

def validates (q : Layout) (id arity : Nat) (t : Aggregate.Flow) :=
  walk q (min 2048 (q.ctx.code.length+1)) id [] (initial arity) [] [] t

end Oath.Source.Compose.Indexed
