import Oath.Wasm.LLVM.Optimized.Calls

namespace Oath.Wasm.LLVM.Optimized
open Ground (Path Eventually must)
open BIR.Generic (Config Wide)
open BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Policy where
  stack : Window := {}
  -- The release link uses local definition numbers. Only the consumer
  -- can bind one of them to the compact identity in the public record.
  owner : Nat := 0

def FaultAt (p : Spec) (policy : Policy) (events : List Event) (y : Trace)
    (owner k : Nat) (o : BIR.Origin) :=
  let r := p.record k o
  policy.owner = owner ∧ sealed y p.base r ∧
    events.filterMap Event.public = r.stores p.base ++ [(p.base+16,2)]

def fault (p : Spec) (policy : Policy) (events : List Event) (y : Trace)
    (owner k : Nat) (o : BIR.Origin) : Check (FaultAt p policy events y owner k o) :=
  let r := p.record k o
  let a := p.base
  match mem : y.state.store.memory,ctl : y.state.control with
  | some m,.trapped .unreachable =>
    if h : policy.owner = owner ∧ y.state.store.poisoned ∧ k < 9 ∧ 0 < p.physical ∧
        (y.log.windows.any fun w => decide (w = (r.stores a).reverse)) ∧ y.state.store.stores = retiredLog a r ∧
        m.record a = some r.words ∧ m.load (a+16) 4 = some 2 ∧
        events.filterMap Event.public = r.stores a ++ [(a+16,2)] then
      some ⟨by
        obtain ⟨id,bad,kind,pos,log,stores,bytes,latch,exact⟩ := h
        obtain ⟨_,seen,eq⟩ := List.any_eq_true.mp log
        rw [of_decide_eq_true eq] at seen
        exact ⟨id,⟨bad,ctl,kind,pos,seen,stores,m,mem,bytes,latch⟩,exact⟩⟩
    else none
  | _,_ => none

def Matches (p : Spec) (policy : Policy) (initial : State) (events : List Event) (y : Trace) :
    Config → Prop
  | (.stop s (.returned (.word a)),_) =>
    s.id = p.id ∧ s.saved = [] ∧ a < 2^p.result.width ∧
      y.state.control = .returned [word p.result a] ∧ y.state.store.poisoned = false ∧
      y.state.store.globals = initial.store.globals ∧ events.filterMap Event.public = []
  | (.stop s (.trap k o caller),_) => FaultAt p policy events y (caller.getD s.id) k o
  | (.stop s .denied,w) => ∃ i, w.mode = .contract ∧ s.saved = [] ∧
      BIR.Generic.fetch p.code (BIR.Generic.point s) = some i ∧ i.action = .trap 4 ∧
      FaultAt p policy events y s.id 4 i.origin
  | _ => False

def compareExit (p : Spec) (policy : Policy) (initial : State) (events : List Event) (y : Trace) :
    (j : Config) → Check (Matches p policy initial events y j)
  | (.stop s (.returned (.word a)),_) =>
    match eq : y.state.control with
    | .returned vs =>
      if h : s.id = p.id ∧ s.saved.isEmpty ∧ a < 2^p.result.width ∧ vs = [word p.result a] ∧
          y.state.store.poisoned = false ∧ y.state.store.globals = initial.store.globals ∧
          events.filterMap Event.public = [] then
        some ⟨by
          obtain ⟨id,empty,small,rfl,post⟩ := h
          exact ⟨id,List.isEmpty_iff.mp empty,small,eq,post⟩⟩
      else none
    | _ => none
  | (.stop s (.trap k o caller),_) => fault p policy events y (caller.getD s.id) k o
  | (.stop s .denied,w) => do
    match hit : BIR.Generic.fetch p.code (BIR.Generic.point s) with
    | none => none
    | some i =>
      if h : w.mode = .contract ∧ s.saved.isEmpty ∧ i.action = .trap 4 then
        let r ← fault p policy events y s.id 4 i.origin
        return ⟨⟨i,h.1,List.isEmpty_iff.mp h.2.1,hit,h.2.2,r.down⟩⟩
      else none
  | _ => none

def Goal (p : Spec) (policy : Policy) (s t : State) (i : Config) (v : State) :=
  ∃ n j events fuel fuel' x y, Path (Wide p.code) i n j ∧
    Runs policy.stack p ⟨fuel,{},s⟩ events x ∧ Runs policy.stack p ⟨fuel',{},t⟩ events y ∧
    Matches p policy s events x j ∧ Matches p policy t events y j ∧ y.state = v

def modeCheck (p : Spec) (policy : Policy) (s t : State) (i : Config)
    {n m : Nat} {events : List Event} {x y : Trace}
    (old : Runs policy.stack p ⟨n,{},s⟩ events x) (new : Runs policy.stack p ⟨m,{},t⟩ events y) :
    Check (Eventually (must Step) (Goal p policy s t i) t) := do
  let j ← source p.code n i
  let a ← compareExit p policy s events x j.val
  let b ← compareExit p policy t events y j.val
  return ⟨new.total (by
    obtain ⟨k,path⟩ := j.property
    exact ⟨k,_,_,_,_,_,_,path,old,new,a.down,b.down,rfl⟩)⟩

def Agreement (p : Spec) (policy : Policy) (s t : State) (a : ABI) (args : List Arg) :=
  ∀ mode, Eventually (must Step) (Goal p policy s t (a.entry.start args mode)) t

def pair (p : Spec) (policy : Policy) (s t : State) (a : ABI) (args : List Arg) (fuel : Nat) :
    Check (Agreement p policy s t a args) := do
  let x ← follow policy.stack p fuel ⟨fuel,{},s⟩
  let y ← follow policy.stack p fuel ⟨fuel,{},t⟩
  if h : x.val.1 = y.val.1 ∧ policy.stack.ready p s.store ∧ policy.stack.ready p t.store then
    have same : Runs policy.stack p ⟨fuel,{},t⟩ x.val.1 y.val.2 := h.1.symm ▸ y.property
    let c ← modeCheck p policy s t (a.entry.start args .contract) x.property same
    let f ← modeCheck p policy s t (a.entry.start args .frozen) x.property same
    return ⟨by intro mode; cases mode; exact c.down; exact f.down⟩
  else none

def Examples (p : Spec) (policy : Policy) (old new : Bytes) (a : ABI) (args : List Arg) :=
  ∃ s t, start old a.symbol (registers a.inputs args) = some s ∧
    start new a.symbol (registers a.inputs args) = some t ∧ Agreement p policy s t a args

def checkArgs (p : Spec) (policy : Policy) (old new : Bytes) (a : ABI)
    (l : {w : W // ∀ ρ, start old a.symbol (a.args.map (V.eval ρ)) = some (w.eval ρ)})
    (r : {w : W // ∀ ρ, start new a.symbol (a.args.map (V.eval ρ)) = some (w.eval ρ)})
    (args : List Arg) : Check (Examples p policy old new a args) := do
  let regs := registers a.inputs args
  let ρ : Env := ⟨fun i => ((Wasm.lookup regs i).map Value.bits).getD 0,fun _ => 0⟩
  if h : regs = a.args.map (V.eval ρ) then
    let ok ← pair p policy (l.val.eval ρ) (r.val.eval ρ) a args (old.length+new.length)
    return ⟨⟨_,_,(congrArg (start old a.symbol) h).trans (l.property ρ),
      (congrArg (start new a.symbol) h).trans (r.property ρ),ok.down⟩⟩
  else none

def Exhaustive (p : Spec) (policy : Policy) (old new : Bytes) (a : ABI) :=
  ∀ args, a.entry.valid .web args → Examples p policy old new a args

def exhaust (p : Spec) (policy : Policy) (old new : Bytes) (a : ABI) (t : Target) :
    Check (Exhaustive p policy old new a) := do
  guard ((a.inputs.map Lane.width).sum ≤ 8 && p.code.all (fun r => !r.2.action.floating))
  let l ← a.launch old t
  let r ← a.launch new t
  if h : (domain a.inputs).all fun args => (checkArgs p policy old new a l r args).isSome then
    return ⟨fun args ok => checked (x := checkArgs p policy old new a l r args)
      (List.all_eq_true.mp h args (complete (xs := a.inputs) ok))⟩
  else none

end Oath.Wasm.LLVM.Optimized
