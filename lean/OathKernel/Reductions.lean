import OathKernel.Allocation

/- Unpack the grouped charges into an application machine. There is one
   tick per visited head or substitution node. Fresh syntax cells cost
   one emission each. The machine is for closed natural-number calls:
   it never substitutes an argument below a residual binder, compares
   neutral heads, reclaims nodes, or checks a proof. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive DB where
  | var (i : Nat)
  | atom (op : Nat)
  | global (value : DB)
  | lam (dom body : DB)
  | app (f x : DB)

structure Edited where
  term : DB
  touched : Bool
  ticks : Nat
  fresh : Nat

def Edited.pair (f : DB → DB → DB) (u v : Edited) : Edited :=
  let touch := u.touched || v.touched
  ⟨f u.term v.term,touch,u.ticks + v.ticks + 1,u.fresh + v.fresh + (if touch then 1 else 0)⟩

def binderArg : List DB → Nat → Option DB
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, i+1 => binderArg xs i

def DB.beta (args : List DB) (cut : Nat) : DB → Option Edited
  | .var i =>
    if i < cut then some ⟨.var i,false,1,0⟩
    else if cut = 0 then (binderArg args i).map (fun a => ⟨a,true,1,0⟩)
    else none
  | .atom op => some ⟨.atom op,false,1,0⟩
  | .global b => some ⟨.global b,false,1,0⟩
  | .app f x => do return Edited.pair .app (← f.beta args cut) (← x.beta args cut)
  | .lam d b => do return Edited.pair .lam (← d.beta args cut) (← b.beta args (cut+1))

def DB.motive := DB.lam (.atom 0) (.atom 0)
def DB.turn (t : DB) := DB.lam (.atom 0) (.lam (.atom 0) t)
def DB.inc (t : DB) := DB.app (.atom 2) t
def DB.recApp (p z s t : DB) := DB.app (.app (.app (.app (.atom 3) p) z) s) t
def DB.plusStep := DB.turn (.inc (.var 0))
def DB.plusFn := DB.global (.turn (.recApp .motive (.var 0) .plusStep (.var 1)))
def DB.twiceStep := DB.turn (.app (.app .plusFn (.var 0)) (.var 0))
def DB.dropStep := DB.turn (.var 0)
def DB.dropFn := DB.global (.lam (.atom 0) (.recApp .motive (.atom 1) .dropStep (.var 0)))

def NatCall.raw : NatCall → DB
  | .zero => .atom 1
  | .succ x => .inc x.raw
  | .alias x => .global x.raw
  | .plus x y => .app (.app .plusFn x.raw) y.raw
  | .addRec x y => .recApp .motive y.raw .plusStep x.raw
  | .power x => .recApp .motive (.inc (.atom 1)) .twiceStep x.raw
  | .drain x => .app .dropFn x.raw
  | .drainRec x => .recApp .motive (.atom 1) .dropStep x.raw

structure RecArgs where
  motive : DB
  seed : DB
  step : DB

/- `pending` contains earlier arguments in reverse order. Each continuation
   saves a primitive elimination while its scrutinee is reduced. -/
inductive Focus where
  | head (t : DB) (args pending : List DB) (stack : List RecArgs)
  | result (h : Option DB) (stack : List RecArgs)

def enterCall (t : DB) (stack : List RecArgs) := Focus.head t [] [] stack

def resumeCall (f : RecArgs) (x : DB) : DB × Nat :=
  let constant := (DB.atom 3, 1)
  let apply := fun (y : DB × Nat) (z : DB) => (DB.app y.1 z,y.2+1)
  let ih := apply (apply (apply (apply constant f.motive) f.seed) f.step) x
  apply (apply (f.step,ih.2) x) ih.1

def advanceCall : Focus → Option (Focus × Nat × Nat)
  | .head (.app g x) args pending ks => some ⟨.head g (x::args) pending ks,1,0⟩
  | .head (.global b) args pending ks => some ⟨.head b args pending ks,1,0⟩
  | .head (.lam _ b) (x::args) pending ks =>
    match b, args with
    | .lam .., _::_ => some ⟨.head b args (x::pending) ks,1,0⟩
    | _, _ => (b.beta (x::pending) 0).map fun u => ⟨.head u.term args [] ks,u.ticks+1,u.fresh⟩
  | .head (.atom 1) [] [] ks => some ⟨.result none ks,1,0⟩
  | .head (.atom 2) [x] [] ks => some ⟨.result (some x) ks,1,0⟩
  | .head (.atom 3) [p,z,s,x] [] ks => some ⟨enterCall x (⟨p,z,s⟩::ks),1,0⟩
  | .result none (f::ks) => some ⟨enterCall f.seed ks,0,0⟩
  | .result (some x) (f::ks) =>
    let b := resumeCall f x
    some ⟨enterCall b.1 ks,0,b.2⟩
  | _ => none

inductive Micro : Focus → Focus → Nat → Nat → Prop where
  | stop {s} : Micro s s 0 0
  | more {s r z t a u b} :
      advanceCall s = some (r,u,b) → Micro r z t a → Micro s z (t+u) (a+b)

def stepsCall : Nat → Focus → Option (Focus × Nat × Nat)
  | 0, s => some ⟨s,0,0⟩
  | n+1, s => do
    let (r,u,b) ← advanceCall s
    let (v,t,a) ← stepsCall n r
    return ⟨v,t+u,a+b⟩

variable {s r v z : Focus} {t a u b n : Nat} {ks : List RecArgs}
  {h : Option NatCall} {x : NatCall}

theorem steps_run (num : Nat) (e : stepsCall num s = some (r,t,a)) : Micro s r t a := by
  induction num generalizing s t a with
  | zero => cases e; exact .stop
  | succ n ih =>
    rw [stepsCall] at e
    cases p : advanceCall s with
    | none => rw [p] at e; contradiction
    | some row =>
      obtain ⟨z,u,b⟩ := row
      rw [p] at e
      change (stepsCall n z).bind _ = _ at e
      cases q : stepsCall n z with
      | none => rw [q] at e; contradiction
      | some row =>
        obtain ⟨y,d,f⟩ := row
        rw [q] at e
        cases e
        exact .more p (ih q)

theorem Micro.thenRun (p : Micro s r t a) (q : Micro r z u b) :
    Micro s z (u+t) (b+a) := by
  induction p with
  | stop => exact q
  | more e _ ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact .more e (ih q)

theorem Micro.unique (p : Micro s r t a) (q : Micro s z u b)
    (end₁ : advanceCall r = none) (end₂ : advanceCall z = none) :
    r = z ∧ t = u ∧ a = b := by
  induction p generalizing u b with
  | stop =>
    cases q with
    | stop => exact ⟨rfl,rfl,rfl⟩
    | more e => rw [end₁] at e; contradiction
  | more e _ ih =>
    cases q with
    | stop => rw [end₂] at e; contradiction
    | more g _ =>
      rw [e] at g
      cases g
      rename_i rest
      obtain ⟨rfl,rfl,rfl⟩ := ih rest end₁
      exact ⟨rfl,rfl,rfl⟩

end OathKernel
