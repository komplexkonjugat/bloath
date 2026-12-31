import Oath.Wasm.LLVM.Optimized.Replay

namespace Oath.Wasm.LLVM.Optimized
open Ground (Path)
open BIR.Generic (Config Wide)
open Structural.Linear (Patch)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

-- Register-only i64 calls use the native output signature of W. Require
-- preservation of the actual store across each instruction of the path.
namespace Scalar
variable {c : Cursor} {t : State} {e : Effect}

theorem emit {xs : Stack} (h : c.emit e xs = some (.tick t)) : t.store.memory = c.store.memory := by
  obtain ⟨_,_,_,_,_,eq⟩ := Cursor.emit_preserves h
  cases eq; rfl

theorem calculation {v : Calculation} {xs : Stack}
    (h : c.calculate e xs v = some (.tick t)) : t.store.memory = c.store.memory := by
  unfold Cursor.calculate at h
  match eq : e.push with
  | [_] =>
    rw [eq] at h
    cases v with
    | exact => exact emit h
    | arithmetic => cases h
    | trap => cases h; rfl
  | [] | _::_::_ => rw [eq] at h; contradiction

def basic : Instr → Bool
  | .call _ | .localGet _ | .localSet _ | .localTee _ | .int32 _ | .int64 _ | .numeric _ => true
  | _ => false

theorem memory {op : Instr} (ok : basic op) (step : c.perform op = some (.tick t)) :
    t.store.memory = c.store.memory := by
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨⟨args,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp step
  cases op with
  | call =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp run
    cases eq; rfl
  | numeric =>
    match args with
    | [_] | [_,_] => exact calculation run
    | [] | _::_::_::_ => contradiction
  | localSet | localTee =>
    match args with
    | [_] =>
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp run
      have result := emit out
      exact result
    | [] | _::_::_ => contradiction
  | localGet | int32 | int64 =>
    cases args with
    | nil =>
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp run
      exact emit out
    | cons => contradiction
  | _ => contradiction

theorem leave {explicit : Bool} (h : c.leave explicit = some (.tick t)) :
    t.store.memory = c.store.memory := by
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
  cases fs : c.callers <;> rw [fs] at eq <;> cases eq <;> rfl

theorem branch {i : Nat} (h : c.branch i = some (.tick t)) :
    t.store.memory = c.store.memory := by
  unfold Cursor.branch at h
  split at h
  · exact leave h
  · cases eq : c.frame.labels.drop i with
    | nil => rw [eq] at h; contradiction
    | cons l ls =>
      rw [eq] at h
      obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp h
      cases r : l.restart with
      | none => rw [r] at hit; cases hit; rfl
      | some p => cases p; rw [r] at hit; cases hit; rfl

theorem condition {i : Nat} {k : Cursor} (h : c.condition = some (i,k)) :
    k.store = c.store := by
  unfold Cursor.condition at h
  cases eq : c.frame.stack <;> rw [eq] at h
  · contradiction
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp h
    cases hit; rfl

def control : Instr → Bool
  | .ret | .finish | .block _ | .br _ | .brIf _ | .select none => true
  | _ => false

theorem controlMemory {op : Instr} (ok : control op) (step : c.execute op = some (.tick t)) :
    t.store.memory = c.store.memory := by
  cases op with
  | ret => exact leave step
  | finish =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp (show c.finish = some (.tick t) from step)
    cases eq : c.frame.labels <;> rw [eq] at h
    · exact leave h
    · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp h
      cases hit; rfl
  | block bt =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp (show c.enter bt false true = some (.tick t) from step)
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp h
    cases hit; rfl
  | br => exact branch step
  | brIf =>
    obtain ⟨⟨i,k⟩,test,go⟩ := Option.bind_eq_some_iff.mp step
    rw [← condition test]
    dsimp only at go
    split at go
    · cases go; rfl
    · exact branch go
  | select ty =>
    obtain ⟨⟨i,k⟩,test,go⟩ := Option.bind_eq_some_iff.mp (show c.select ty = some (.tick t) from step)
    rw [← condition test]
    dsimp only at go
    match eq : k.frame.stack with
    | [] | [_] => rw [eq] at go; contradiction
    | _::_::_ =>
      rw [eq] at go
      obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp go
      cases hit; rfl
  | _ => contradiction

theorem unchanged {op : Instr} {s : W} {ρ : Env}
    (ok : basic op ∨ control op)
    (h : issue ((s.code (op::s.frame.code)).eval ρ) = some (.tick t)) :
    t.store.memory = s.store.memory := by
  have d := (issued h).2.1
  rw [dispatch] at d
  split at d
  · contradiction
  change (s.cursor ρ).execute op = _ at d
  rcases ok with b|b
  · apply memory (c := s.cursor ρ) b
    cases op <;> first | exact d | contradiction
  · exact controlMemory b d

def Issued (c : Context) (s : W) (op : Instr) (e : Edge) :=
  ∀ ρ, On c.cuts ρ → issue ((s.code (op::s.frame.code)).eval ρ) = some (e.plan s ρ)

def resolve (c : Context) (s : W) (op : Instr) : Build (Issued c s op) := do
  let a ← s.issueAt op
  match edge : a.val with
  | .fork test yes no =>
    let b ← Context.test c.cuts test
    return ⟨.next (if b.val then yes else no),by
      intro ρ ok
      rw [a.property,edge,Edge.plan,Edge.plan,b.property ρ ok]
      cases b.val <;> rfl⟩
  | _ => return ⟨a.val,fun ρ _ => a.property ρ⟩

def issueAt (c : Context) (s : W) (op : Instr) : Build (Issued c s op) :=
  match op with
  | .numeric k =>
    match Numeric.effect k with
    | some ⟨[_,_],[_]⟩ => do
      let st ← c.binaryStack k s.frame.stack
      let pre := s.code (.numeric k::s.frame.code)
      let t := s.stack st.val
      if h : s.store.poisoned = false ∧ (pre.eval blank).typed ∧ (t.eval blank).typed then
        return ⟨.next t,by
          intro ρ ok
          apply Structural.issuing ((pre.uniform ρ blank).trans h.2.1)
            ((t.uniform ρ blank).trans h.2.2) rfl
          rw [dispatch,show (pre.eval ρ).store.poisoned = false from h.1]
          exact st.property s rfl ρ ok⟩
      else none
    | _ => resolve c s (.numeric k)
  | op => resolve c s op

def Safe (c : Context) (x : Exit) (s : W) :=
  ∀ ρ, On c.cuts ρ → s.store.memory = some c.image.mem → ∃ v, Route (s.eval ρ) v ∧ x.post c ρ v

def run (c : Context) (x : Exit) : (n : Nat) → (s : W) → Check (Safe c x s)
  | 0,_ => none
  | n+1,s => do
    match eq : s.frame.code with
    | [] => none
    | op::ops =>
      let u := s.code ops
      if ok : basic op ∨ control op then
        let a ← issueAt c u op
        have same : u.code (op::u.frame.code) = s := by simp [u,W.code,← eq]
        match edge : a.val with
        | .next t =>
          let next ← run c x n t
          return ⟨by
            intro ρ cuts mem
            have step := a.property ρ cuts
            rw [edge,Edge.plan] at step
            obtain ⟨v,path,post⟩ := next.down ρ cuts ((unchanged ok step).trans mem)
            rw [same] at step
            exact ⟨v,.tick step path,post⟩⟩
        | .returned v =>
          if h : x.returned c.spec v ∧ s.store.poisoned = false ∧
              s.store.globals = c.image.inst.globals ∧ s.store.stores = [] then
            return ⟨by
              intro ρ cuts mem
              have step := a.property ρ cuts
              rw [edge,Edge.plan,same] at step
              exact ⟨_,.tick step (.done rfl),x.ret h.1 mem (.refl ..) rfl h.2.1 h.2.2.1 h.2.2.2⟩⟩
          else none
        | _ => none
      else none

end Scalar

structure Start where
  p : Spec
  w : Policy
  s : W
  limit : Nat

namespace Start
def Covers (a : Start) (g : Cuts) (s : StackIR) (m : BIR.Generic.Memory) :=
  ∀ ρ, On g ρ → ∀ mode, ∃ n j v, Path (Wide a.p.code) (StackIR.config s m ρ mode) n j ∧
    Route (a.s.eval ρ) v ∧ Matches a.p a.w a.s.store v j

def leaf (a : Start) (g : Cuts) (x : Exit) :
    Check (∀ ρ, On g ρ → ∀ mode, ∃ v, Route (a.s.eval ρ) v ∧
      Matches a.p a.w a.s.store v (x.config ρ mode)) := do
  match mem : a.s.store.memory with
  | none => none
  | some m =>
    let c : Context := ⟨⟨a.s.store,m,a.limit⟩,a.p,a.w,g⟩
    have same : {c.image.inst with memory := some c.image.mem} = a.s.store := by
      change {a.s.store with memory := some m} = _
      rw [← mem]
    if h : a.s.out = [.i32] ∧ a.s.store.stores = [] then
      let t : Loops.T := {frame := a.s.frame,globals := a.s.store.globals,calls := a.s.callers}
      let l : Layout := {shadow := m}
      let proof ← c.run x a.limit t l
      return ⟨by
        intro ρ ok mode
        have live : Live c.image c.w c.spec l ρ m :=
          ⟨.refl ..,.refl ..,fun _ => rfl,fun _ e => nomatch e⟩
        obtain ⟨v,path,post⟩ := proof.down ρ ok m live
        have init : t.state c.image m ρ = a.s.eval ρ := by
          simp only [t,Loops.T.state,Loops.T.machine,c,← h.2,← mem,← h.1,W.eval,W.cursor]
        have final := post mode
        rw [same] at final
        exact ⟨v,init ▸ path,final⟩⟩
    else do
      let proof ← Scalar.run c x a.limit a.s
      return ⟨by
        intro ρ ok mode
        obtain ⟨v,path,post⟩ := proof.down ρ ok mem
        have final := post mode
        rw [same] at final
        exact ⟨v,path,final⟩⟩

def follow (a : Start) : (n : Nat) → (g : Cuts) → (s : StackIR) → (m : BIR.Generic.Memory) →
    Check (a.Covers g s m)
  | 0,_,_,_ => none
  | n+1,g,s,m => do
    match hit : BIR.Generic.fetch a.p.code ⟨s.id,s.frame.block,s.frame.pc⟩ with
    | none => none
    | some i =>
      let z ← StackIR.step g s m i.origin i.action
      have advance (commit : z.val.commits) (ρ : Env) (ok : On g ρ) (mode : BIR.Mode) :
          Wide a.p.code (StackIR.config s m ρ mode) (StackIR.after s m ρ mode z.val) := by
        have e := z.property commit ρ ok mode a.p.code i rfl rfl
        have target : BIR.Generic.fetch a.p.code (BIR.Generic.point (StackIR.eval s ρ)) = some i := hit
        apply Wide.canonical
        apply (BIR.Generic.tick_iff target {memory := m,mode} e).mpr
        cases z.val <;> rfl
      match eq : z.val with
      | .split (x,k) =>
        let left ← follow a n (⟨x,k,true⟩::g) s m
        let right ← follow a n (⟨x,k,false⟩::g) s m
        return ⟨by
          intro ρ ok
          have h := ok.cut x k
          cases b : decide (x.eval ρ < k) <;> rw [b] at h
          · exact right.down ρ h
          · exact left.down ρ h⟩
      | .step t u =>
        let next ← follow a n g t u
        return ⟨by
          intro ρ ok mode
          have edge := advance (by rw [eq]; rfl) ρ ok mode
          rw [eq,StackIR.after] at edge
          obtain ⟨_,_,_,path,post⟩ := next.down ρ ok mode
          exact ⟨_,_,_,Ground.join (.more .nil edge) path,post⟩⟩
      | .done r =>
        let next ← a.leaf g ⟨s,m,r⟩
        return ⟨by
          intro ρ ok mode
          have edge := advance (by rw [eq]; rfl) ρ ok mode
          rw [eq] at edge
          obtain ⟨_,post⟩ := next.down ρ ok mode
          exact ⟨_,_,_,.more .nil edge,post⟩⟩
end Start

def Symbolic (p : Spec) (w : Policy) (wasm : Bytes) (a : ABI) :=
  ∀ args, a.entry.valid .web args → ∀ mode, ∃ s n j v,
    start wasm a.symbol (registers a.inputs args) = some s ∧
    Path (Wide p.code) (a.entry.start args mode) n j ∧ Route s v ∧ Matches p w s.store v j

def validate (p : Spec) (w : Policy) (wasm : Bytes) (a : ABI) (t : Target) :
    Check (Symbolic p w wasm a) := do
  let s ← a.launch wasm t
  guard (w.stack.ready p s.val.store)
  let root : Start := ⟨p,w,s.val,wasm.length⟩
  let proof ← root.follow wasm.length [] (StackIR.initial a) .empty
  return ⟨by
    intro args valid mode
    obtain ⟨ρ,eq⟩ := represent (xs := a.inputs) valid 0
    have same : actual (input ρ) a.inputs 0 = args :=
      (actual_eq a.inputs (input ρ) ρ 0 fun _ _ => rfl).trans eq
    rw [← same,registers_actual,← a.start]
    obtain ⟨_,_,_,path,post⟩ := proof.down (input ρ)
      ⟨fun _ => rfl,fun _ e => nomatch e⟩ mode
    rw [StackIR.config,StackIR.beginCall] at path
    exact ⟨_,_,_,_,s.property (input ρ),path,post⟩⟩

end Oath.Wasm.LLVM.Optimized
