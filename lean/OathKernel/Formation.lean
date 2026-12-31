import OathKernel.HeadCost

/- A symbolic type-formation trace, restricted to fully applied constants
   and globals with first-order telescopes. Unsupported comparisons stop.
   The trace extracts every demand to reduce an index against zero, along
   with its scratch offset. Locations stand for equality of addresses;
   they are disjoint between the signature, declarations, final statement
   and the local allocation region. A proof body occupies no such location. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Work where
  ticks : Nat
  size : Nat
  peak : Nat
  demands : List (Nat × DB)

def Work.seq (p q : Work) : Work :=
  ⟨p.ticks+q.ticks,p.size+q.size,max p.peak (p.size+q.peak),
    p.demands ++ q.demands.map (fun v => (p.size+v.1,v.2))⟩

def Work.free (p : Work) : Work := {p with size := 0}
def Work.pay (k : Nat) : Work := ⟨k,0,0,[]⟩
def Work.write (k a : Nat) : Work := ⟨k,a,a,[]⟩
def Work.ask (k : Nat) (v : DB) : Work := ⟨k,0,0,[(0,v)]⟩

inductive SlotRef where
  | const (loc tag : Nat)
  | global (loc slot : Nat) (body : DB)
  | app (loc : Nat) (f x : SlotRef)
  | param (i : Nat)

def SlotRef.address : SlotRef → Nat
  | .const n _ | .app n .. | .global n .. => n
  | .param i => 32+i

def SlotRef.view : SlotRef → DB
  | .const _ op => .atom op
  | .global _ _ b => .global b
  | .app _ f x => .app f.view x.view
  | .param i => .var i

def SlotRef.identical (a b : SlotRef) : Bool × Nat :=
  if a.address = b.address then (true,1)
  else match a,b with
  | .const _ p,.const _ q | .global _ p _,.global _ q _ => (decide (p = q),1)
  | .app _ f x,.app _ g y =>
    if f.address = g.address ∧ x.address = y.address then (true,1)
    else
      let first := f.identical g
      if first.1 then
        let last := x.identical y
        (last.1,1+first.2+last.2)
      else (false,1+first.2)
  | _,_ => (false,1)
termination_by structural a

def SlotRef.compare (a b : SlotRef) : Option Work := do
  if a.address = b.address then return .pay 1
  let e := a.identical b
  if e.1 then return .pay (1+e.2)
  match a,b with
  | .app _ f x,.app _ g y =>
    let c := f.identical g
    if c.1 then return (Work.pay (1+e.2+c.2)).seq (← x.compare y)
    else none
  | .const _ 1,_ => return .ask (1+e.2+1) b.view
  | _,_ => none
termination_by structural a

def SlotRef.lookup : List SlotRef → Nat → Option SlotRef
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => lookup xs i

structure Prepared where
  term : SlotRef
  ticks : Nat
  added : Nat

def SlotRef.rewrite (args : List SlotRef) (base : Nat) : SlotRef → Option Prepared
  | .param i => do return ⟨← lookup args i,1,0⟩
  | .const n op => some ⟨.const n op,1,0⟩
  | .global n i b => some ⟨.global n i b,1,0⟩
  | .app n f x => do
    let u ← f.rewrite args base
    let v ← x.rewrite args (base+u.added)
    let count := u.added+v.added
    let time := u.ticks+v.ticks+1
    if u.term.address = f.address ∧ v.term.address = x.address then
      return ⟨.app n f x,time,count⟩
    else return ⟨.app (1000+(base+count)) u.term v.term,time,count+1⟩

def SlotRef.applyArgs (a : SlotRef) (args : List SlotRef) (base : Nat) : Option Prepared :=
  if args.isEmpty then some ⟨a,0,0⟩ else a.rewrite args base

def Prepared.cost (w : Prepared) := Work.write w.ticks w.added

structure Inference where
  domains : List SlotRef
  result : SlotRef
  earlier : List SlotRef := []
  cost : Work := .pay 1

/- Signature aliases: universe 0 has tag 25, other tags are the positions
   of the primitive constants. In this fragment earlier globals are the
   unary drain (slot 0) and one closed natural (slot 1 or 2). -/
def SlotRef.signature (p : SlotRef) : Option Inference :=
  let U := SlotRef.const 25 25
  let N := SlotRef.const 0 0
  let zero := SlotRef.const 1 1
  let V := SlotRef.const 4 4
  match p with
  | .const _ 0 | .const _ 15 => some {domains := [],result := U}
  | .const _ 1 => some {domains := [],result := N}
  | .const _ 4 => some {domains := [U,N],result := U}
  | .const _ 5 => some {domains := [U],result := .app 41 (.app 40 V (.param 0)) zero}
  | .const _ 8 => some {domains := [U,.param 0,.param 1],result := U}
  | .global _ 0 _ => some {domains := [.const 50 0],result := .const 50 0}
  | .global _ _ _ => some {domains := [],result := .const 51 0}
  | _ => none

def SlotRef.synthesize (base : Nat) : SlotRef → Option Inference
  | .app _ f x => do
    let fn ← f.synthesize base
    let dom::tail := fn.domains | none
    let start := ((Work.pay 1).seq fn.cost).seq (.pay 1)
    let expected ← dom.applyArgs fn.earlier (base+start.size)
    let actual ← x.synthesize (base+start.size+expected.added)
    if !actual.domains.isEmpty then none else
      let eq ← actual.result.compare expected.term
      let work := start.seq ((expected.cost.seq actual.cost).seq eq).free
      let args := x::fn.earlier
      if tail.isEmpty then
        let out ← fn.result.applyArgs args (base+work.size)
        return {domains := [],result := out.term,cost := work.seq out.cost}
      else return ⟨tail,fn.result,args,work⟩
  | t => t.signature

def SlotRef.formation (p : SlotRef) : Option Work := do
  let q ← p.synthesize 0
  if !q.domains.isEmpty then none else
    let .const _ 25 := q.result | none
    return (q.cost.seq (.pay 1)).free

def indexTerm (x : NatCall) := SlotRef.app 102
  (.global 100 0 (.lam (.atom 0) (.recApp .motive (.atom 1) .dropStep (.var 0))))
  (.global 101 2 x.raw)

def indexClaim (x : NatCall) (implicitIndex : Bool) : SlotRef :=
  let bool := SlotRef.const 103 15
  let vec := SlotRef.app 105 (.const 104 4) bool
  let nil := SlotRef.app 107 (.const 106 5) bool
  let eq := SlotRef.const 108 8
  let goal := fun ty a b => SlotRef.app 111 (.app 110 (.app 109 eq ty) a) b
  if implicitIndex then goal (.app 112 vec (indexTerm x)) nil nil
  else goal (.const 113 0) (indexTerm x) (.const 114 1)

theorem explicit_formation (x : NatCall) :
    (indexClaim x false).formation = some ⟨25,0,0,[]⟩ := by rfl

theorem vector_formation (x : NatCall) :
    (indexClaim x true).formation =
      some ⟨74,0,2,[(2,(indexTerm x).view),(2,(indexTerm x).view)]⟩ := by rfl

end OathKernel
