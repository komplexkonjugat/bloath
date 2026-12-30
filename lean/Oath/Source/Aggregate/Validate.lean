import Oath.Source.Aggregate.Bounds

/- Walk each reachable branch in the decoded image. At a loop header
   keep the live source locals and independently rechecked room facts.
   A callee sees only the arguments supplied by the actual Call row. -/
namespace Oath.Source.Aggregate
open BIR (Loc)
open BIR.Generic (Code Action Binding fetch)
set_option backward.match.sparseCases false

abbrev Store := BIR.Frame Value
abbrev Saved := List (BIR.Saved Value)
abbrev Args := List (BIR.Generic.Input × Value)

structure Context where
  code : Code
  locals : Nat → Nat → Option Nat

structure Header where
  fn : Nat
  label : Nat
  block : Nat
  cells : List Nat
  facts : Facts
  body : Flow

abbrev Heads := List Header

def loops (hs : Heads) : Loops := hs.map fun h => (h.label,h.body)

def findHead (label : Nat) : Heads → Option (Header × Heads)
  | [] => none
  | h::hs => if h.label = label then some (h,hs) else findHead label hs

def seed : List Nat → Loc → Option Value
  | [],_ => none
  | i::is',j => if j = .slot i then some (.input i) else seed is' j

def Header.store (h : Header) : Store := ⟨h.block,0,seed h.cells⟩

def aligned (s : Store) (args : Env) (cells : List Nat) : Bool :=
  cells.all fun i => (args.lookup i).any fun v => decide (s.get (.slot i) = some v)

def forget (s : Store) (d : Loc) : Store :=
  ⟨s.block,s.pc+1,fun j => if j = d then none else s.get j⟩

def agrees (s : Store) : Nat → Args → List Binding → Bool
  | _,[],[] => true
  | j,(ty,v)::vs,b::bs =>
    decide (b.path = [] ∧ b.slot = j ∧ b.type = ty ∧ s.get b.src = some v) &&
      agrees s (j+1) vs bs
  | _,_,_ => false

def argStore (args : Args) : Store :=
  ⟨0,0,fun
    | .slot i => (byIndex args i).map Prod.snd
    | .reg _ => none⟩

abbrev Go := Nat → Heads → Store → Saved → Facts → Flow → Bool

def jump (go : Go) (fn : Nat) (hs : Heads) (s : Store) (ss : Saved)
    (fs : Facts) (t : Flow) (j : Nat) : Bool :=
  match t with
  | .loop label env body =>
    let h : Header := ⟨fn,label,j,env.map Prod.fst,carry env fs,body ()⟩
    if ss.isEmpty ∧ aligned s env h.cells = true then
      go fn (h::hs) h.store [] h.facts h.body
    else false
  | .again l env =>
    match findHead l hs with
    | none => false
    | some (h,_) =>
      if j = h.block then
        decide (fn = h.fn ∧ ss.isEmpty) && aligned s env h.cells &&
          h.facts.all fun f => decide (f ∈ carry env fs)
      else go fn hs (s.goto j) ss fs t
  | .perform .. | .test .. | .switch .. | .borrow .. | .drop .. | .enter .. | .leave .. |
    .ret .. | .fail .. | .outside => go fn hs (s.goto j) ss fs t

inductive Candidate where
  | literal (d n : Nat)
  | copy (d a : Loc) (take : Bool)
  | jump (j : Nat)
  | branch (c y n : Nat)
  | switch (c : Nat) (cases : List (Nat × Nat)) (fallback : Nat)
  | call (d w g : Nat) (args : List Binding) (data : Bytes)
  | ret (r : Nat)
  | trap (k : Nat)
  | drop (j : Nat)
  | borrow (d j w : Nat)
  | operation (op : Op) (r : Wiring)

def Candidate.action : Candidate → Action
  | .literal d n => .literal d n
  | .copy d a b => .copy d a b
  | .jump j => .jump j
  | .branch c y n => .branch c y n
  | .switch c arms z => .switch c arms z
  | .call d w g args data => .direct d w g args data
  | .ret r => .ret r
  | .trap k => .trap k
  | .drop j => .drop j
  | .borrow d j w => .bufField d j (.word w) false
  | .operation op r => r.action op

def propose (t : Flow) : Action → Option Candidate
  | .literal d n => some (.literal d n)
  | .copy d a b => some (.copy d a b)
  | .jump j => some (.jump j)
  | .branch c y n => some (.branch c y n)
  | .switch c arms z => some (.switch c arms z)
  | .direct d w g args data => some (.call d w g args data)
  | .ret r => some (.ret r)
  | .trap k => some (.trap k)
  | .drop j => some (.drop j)
  | .bufField d j (.word w) false => some (.borrow d j w)
  | a =>
    match t with
    | .perform _ op .. => (wiring a).map (.operation op)
    | .test .. | .switch .. | .loop .. | .again .. | .borrow .. | .drop .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside => none

def addressed (q : Context) (fn : Nat) (r : Wiring) : Option Nat → Bool
  | none => true
  | some l => decide (q.locals fn l = some r.slot ∧ r.base = .slot r.slot)

def accept (q : Context) (go : Go) (fn : Nat) (hs : Heads) (s : Store)
    (ss : Saved) (fs : Facts) (t : Flow) (origin : BIR.Origin) : Candidate → Bool
  | .literal d n => go fn hs (s.write (.reg d) (.word n)) ss fs t
  | .copy d a take =>
    match s.get a with
    | none => false
    | some v => go fn hs (s.write d v (if take then some a else none)) ss fs t
  | .jump j => jump go fn hs s ss fs t j
  | .branch c y n =>
    match t with
    | .test v yes no =>
      if s.get (.reg c) = some v then
        go fn hs (s.goto y) ss (.test v::fs) (yes ()) && go fn hs (s.goto n) ss fs (no ())
      else false
    | .perform .. | .switch .. | .loop .. | .again .. | .borrow .. | .drop .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside => false
  | .switch c arms z =>
    match t with
    | .switch v tags next =>
      if s.get (.reg c) = some v ∧ tags = arms.map Prod.fst ∧ tags.Nodup then
        (arms.all fun (tag,b) => go fn hs (s.goto b) ss fs (next (some tag))) &&
          go fn hs (s.goto z) ss fs (next none)
      else false
    | .perform .. | .test .. | .loop .. | .again .. | .borrow .. | .drop .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside => false
  | .call d w g bs _ =>
    match t with
    | .enter o f width args body =>
      if origin = some o ∧ g = f ∧ w = width ∧ agrees s 0 args bs = true then
        go f hs (argStore args) (⟨fn,s,d⟩::ss) fs (body ())
      else false
    | .perform .. | .test .. | .switch .. | .loop .. | .again .. | .borrow .. | .drop .. |
      .leave .. | .ret .. | .fail .. | .outside => false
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
    | .fail j o => decide (k = j ∧ origin = o ∧ (k = 3 ∨ k = 8))
    | .perform .. | .test .. | .switch .. | .loop .. | .again .. | .borrow .. | .drop .. |
      .enter .. | .leave .. | .ret .. | .outside => false
  | .drop j =>
    match t with
    | .drop l v next =>
      if q.locals fn l = some j ∧ s.get (.slot j) = some v then
        go fn hs (forget s (.slot j)) ss fs (next ())
      else false
    | .perform .. | .test .. | .switch .. | .loop .. | .again .. | .borrow .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside => false
  | .borrow d j w =>
    match t with
    | .borrow o l width v next =>
      if origin = some o ∧ width = w ∧ q.locals fn l = some j ∧ s.get (.slot j) = some v then
        go fn hs (forget s (.reg d)) ss fs (next ())
      else false
    | .perform .. | .test .. | .switch .. | .loop .. | .again .. | .drop .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside => false
  | .operation op r =>
    match t with
    | .perform o k args next root =>
      if op = k ∧ origin = some o ∧ addressed q fn r root = true ∧ (r.inputs op).map s.get = args.map some ∧
          (r.inferred = false ∨ justified fs op args = true) then
        go fn hs (s.write (r.output op) (apply op args)) ss (remember fs op args) (next ())
      else false
    | .test .. | .switch .. | .loop .. | .again .. | .borrow .. | .drop .. | .enter .. |
      .leave .. | .ret .. | .fail .. | .outside => false

def walk (q : Context) : Nat → Go
  | 0 => fun _ _ _ _ _ _ => false
  | k+1 => fun fn hs s ss fs t =>
    match fetch q.code ⟨fn,s.block,s.pc⟩ with
    | none => false
    | some i =>
      match propose t i.action with
      | none => false
      | some a =>
        if i.action = a.action ∧ i.action.floating = false then
          accept q (walk q k) fn hs s ss fs t i.origin a
        else false

end Oath.Source.Aggregate
