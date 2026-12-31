import Oath.BIR.Generic.ImmutableFrame

/- The immutable instance of Certificate enters one observation at a
   time. Its continuation sees the live register even when the eventual
   return discards it. A resume carries the simultaneous loop transfer. -/
namespace Oath.BIR.Generic.Immutable
open Loops (Word Cond Store)
open Recursion (extend)
open Scalar (Answer)
set_option backward.match.sparseCases false

abbrev Oracle := Nat → Nat → Answer

inductive Effect where
  | length (slot : Nat)
  | read (slot : Nat) (index : Word) (bounds : Bounds)
  | trunc (a : Word)
  | call (id : Nat) (a b : Word)

def Effect.ty : Effect → Ty
  | .length _ => .u64
  | _ => .u32

def Effect.eval (xs : Views) (call : Oracle) (x : Scalar.Inputs) (s : BIR.Values) :
    Effect → Option Nat
  | .length j => some (xs j).length
  | .read j i b => if permits (i.eval x s) b then V31.nth (xs j) (i.eval x s) else none
  | .trunc a => some (narrow (a.eval x s))
  | .call _ a b =>
    let i := a.eval x s
    let j := b.eval x s
    if i < 2^32 ∧ j < 2^32 ∧ i < j then
      match call i j with
      | .returned n => some n
      | .fault | .denied => none
    else none

def effect (p : Main) (target : Option Nat) (f : Store) : Access → Option (Nat × Effect)
  | .length d j => if V31.nth p.params j = some (.view none) then some (d,.length j) else none
  | .read d j r e b => do
    if V31.nth p.params j = some (.view e) then return (d,.read j (← Loops.num f .u64 r) b) else none
  | .trunc d r => do return (d,.trunc (← Loops.num f .u64 r))
  | .call d id i j _ => do
    if target = some id then return (d,.call id (← Loops.num f .u32 i) (← Loops.num f .u32 j))
    else none

abbrev Path := Certificate Cond Word (Effect ⊕ Loops.Transfer)

def observe (xs : Views) (call : Oracle) (x : Scalar.Inputs) (s : BIR.Values)
    (k : Loops.Resume) : Path → Answer
  | .returned _ a => .returned (Loops.Output.eval x s a)
  | .resume _ (.inr ts) => k (Loops.transfer x s ts)
  | .guard _ c t => if c.eval x s then observe xs call x s k t else .fault
  | .branch _ c t f =>
    if c.eval x s then observe xs call x s k t else observe xs call x s k f
  | .enter _ (.inl op) t =>
    match op.eval xs call x s with
    | none => .fault
    | some n => observe xs call (extend n 0 x) s k t
  | .trap .. | .resume _ (.inl _) | .enter _ (.inr _) _ => .fault

def check (site : Site) : Option Cond → Path → Path
  | some c,t => .guard site c t
  | none,t => t

def uniform (fields : Fields) : Path → Bool
  | .resume _ (.inr ts) => decide (Loops.fields (Loops.schema ts) = fields)
  | .guard _ _ t | .enter _ (.inl _) t => uniform fields t
  | .branch _ _ t f => uniform fields t && uniform fields f
  | .trap .. | .returned .. => true
  | .resume _ (.inl _) | .enter _ (.inr _) _ => false

def resumes : Path → Bool
  | .resume .. => true
  | .guard _ _ t | .enter _ _ t => resumes t
  | .branch _ _ t f => resumes t || resumes f
  | _ => false

abbrev Edge := Loops.Cut × Nat

def walk (p : Image) (target : Option Nat) (edge : Option Edge) :
    Nat → Nat → Nat → Store → Option (Path × Nat)
  | 0,_,_,_ | _,0,_,_ => none
  | depth+1,budget+1,offset,f => do
    let k := Loops.site p.main.layout f
    let i ← fetch p.code k
    match Access.project i.action with
    | some op =>
      if op.action = i.action then
        let (d,e) ← effect p.main target f op
        let (t,left) ← walk p target edge depth budget (offset+2) (bindFrame f d e.ty)
        return (.enter k (.inl e) t,left)
      else none
    | none =>
      if immutable p.main i.action then
        let (next,o) ← Loops.step p.code p.main.layout f
        match next with
        | .advance v g =>
          let (t,left) ← walk p target edge depth budget offset v
          return (check k g t,left)
        | .fork c y n =>
          let (yes,left) ← walk p target edge depth budget offset (f.goto y)
          let (no,rest) ← walk p target edge depth left offset (f.goto n)
          return (.branch k c yes no,rest)
        | .returned v => return (.returned k v,budget)
        | .trap kind => return (.trap k kind o true,budget)
        | .jump j =>
          match edge with
          | none => walk p target edge depth budget offset (f.goto j)
          | some (cut,src) =>
            if j = cut.header then
              guard (f.block = src)
              return (.resume k (.inr (← snapshot cut f offset)),budget)
            else walk p target edge depth budget offset (f.goto j)
      else none

structure Body where
  fields : Fields
  initial : Path
  visit : Path

def Body.uniform (b : Body) :=
  Immutable.uniform b.fields b.initial = true ∧ Immutable.uniform b.fields b.visit = true

def visits (visit : Path) (xs : Views) (call : Oracle) (x : Scalar.Inputs) :=
  Loops.iterate (fun more v => observe xs call x v more visit)

def Body.run (b : Body) (xs : Views) (call : Oracle) (x : Scalar.Inputs) (k : Nat) :=
  observe xs call x emptyValues (visits b.visit xs call x k) b.initial

def recoverVisit (p : Image) (target : Option Nat) : Option Path := do
  match p.main.cut with
  | none => return .trap ⟨0,0,0⟩ 0 none true
  | some cut =>
    let (t,_) ← walk p target (some (cut,cut.latch)) 128 128 0 cut.frame
    if resumes t then some t else none

def recover (p : Image) (target : Option Nat) : Option Body := do
  let (t,_) ← walk p target (p.main.cut.map fun c => (c,c.preheader)) 128 128 0 (initial p.main)
  let fs := (p.main.cut.map fun c => Loops.fields c.cells).getD []
  let v ← recoverVisit p target
  guard (uniform fs t && uniform fs v && (resumes t == p.main.cut.isSome))
  return ⟨fs,t,v⟩

theorem uniform_of_recover (ok : recover p target = some b) : b.uniform := by
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟩,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  unfold guard at valid
  split at valid
  · exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ‹_›).1
  · contradiction

end Oath.BIR.Generic.Immutable
