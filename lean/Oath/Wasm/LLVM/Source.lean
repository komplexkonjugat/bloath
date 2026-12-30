import Oath.Wasm.LLVM.Frame

/- Follow the actual linked control graph. A symbolic instruction returns
   a witness for a Wide edge in either mode, including the complete frame
   and world. Fuel only bounds search; exhaustion never validates. -/
namespace Oath.Wasm.LLVM
open BIR (Origin Bounds)
open BIR.Generic (Code Config World Wide Action Instruction fetch Integer)
open Ground (Path)
set_option backward.match.sparseCases false

inductive Result where
  | word (x : E)
  | trap (kind : Nat) (origin : Origin)
  deriving DecidableEq

def Result.exit (mode : BIR.Mode) (ρ : Env) : Result → BIR.Generic.Exit
  | .word x => .returned (.word (x.eval ρ))
  | .trap k o => if k = 4 ∧ mode = .contract then .denied else .trap k o

namespace B

def start (s : B) (ρ : Env) (mode : BIR.Mode) : Config :=
  (.run (s.eval ρ),{memory := .empty,mode})

def finish (s : B) (ρ : Env) (mode : BIR.Mode) (r : Result) : Config :=
  (.stop (s.eval ρ) (r.exit mode ρ),{memory := BIR.Generic.Memory.empty.unwind,mode})

abbrev Move := Except Result B

def after (s : B) (ρ : Env) (mode : BIR.Mode) : Move → Config
  | .ok t => t.start ρ mode
  | .error r => s.finish ρ mode r

def Valid (s : B) (Γ : Facts) (o : Origin) (a : Action) (m : Move) :=
  ∀ (ρ : Env), TrueAt Γ ρ → ∀ (mode : BIR.Mode) (p : Code) (i : Instruction),
    fetch p (BIR.Generic.point (s.eval ρ)) = some i → i.action = a → i.origin = o →
      Wide p (s.start ρ mode) (s.after ρ mode m)

theorem tick {s : B} {ρ : Env} {mode : BIR.Mode} {p : Code} {i : Instruction} {m : Move}
    (hit : fetch p (BIR.Generic.point (s.eval ρ)) = some i)
    (run : BIR.Generic.execute p mode (s.eval ρ) .empty i =
      .tick (s.after ρ mode m).1 (s.after ρ mode m).2.memory) :
    Wide p (s.start ρ mode) (s.after ρ mode m) := by
  apply Wide.canonical
  apply (BIR.Generic.tick_iff hit {memory := .empty,mode} run).mpr
  cases m <;> rfl

def guardOp (s : B) (Γ : Facts) (o : Origin) (d : Nat) (t : Integer)
    (op : BIR.Generic.Arithmetic) (x y : Nat) (tag : Bounds) :
    Build (s.Valid Γ o (.guard (.arithmetic d t op x y) tag)) := do
  let a ← s.reg x
  let b ← s.reg y
  if raw : a.val.hi < t.modulus ∧ b.val.hi < t.modulus then
    let c ← compute Γ t op a.val b.val
    match eq : c.val with
    | .ok z =>
      if good : tag = .proved ∨ tag = .checked then
        return ⟨.ok (s.write (.reg d) z),by
          intro ρ ok mode p i hit act atSite
          have ev := c.property ρ ok
          rw [eq] at ev
          apply tick hit
          rcases good with rfl|rfl <;>
            simp [BIR.Generic.execute,act,BIR.Generic.checked,BIR.Generic.checked.resolve,
              BIR.Generic.Check.eval,a.property,b.property,guard,E.small ρ raw.1,E.small ρ raw.2,
              ev,Except.map,after,start,write_eval,BIR.Generic.write]⟩
      else none
    | .error k =>
      if check : tag = .checked ∧ k ≠ 4 then
        return ⟨.error (.trap k o),by
          intro ρ ok mode p i hit act atSite
          have ev := c.property ρ ok
          rw [eq] at ev
          apply tick hit
          simp [BIR.Generic.execute,act,check.1,check.2,BIR.Generic.checked,BIR.Generic.checked.resolve,
            BIR.Generic.Check.eval,a.property,b.property,guard,E.small ρ raw.1,E.small ρ raw.2,
            ev,Except.map,after,finish,BIR.Generic.finish,atSite,Result.exit]⟩
      else none
  else none

def step (s : B) (Γ : Facts) (o : Origin) (a : Action) : Build (s.Valid Γ o a) :=
  match a with
  | .literal d n => some ⟨.ok (s.write (.reg d) (.num n)),by
    intro ρ _ mode p i hit act _
    apply tick hit
    simp [BIR.Generic.execute,act,after,start,write_eval,BIR.Generic.write,E.eval]⟩
  | .copy d x take => do
    let v ← s.read x
    return ⟨.ok (s.write d v.val (if take then some x else none)),by
      intro ρ _ mode p i hit act _
      apply tick hit
      simp [BIR.Generic.execute,act,v.property,after,start,write_eval]⟩
  | .binary d t k i j => do
    let x ← s.reg i
    let y ← s.reg j
    let z ← binary t k x.val y.val
    return ⟨.ok (s.write (.reg d) z.val),by
      intro ρ _ mode p i hit act _
      apply tick hit
      simp [BIR.Generic.execute,act,x.property,y.property,z.property,after,start,write_eval,
        BIR.Generic.write]⟩
  | .cast d src dst i => do
    let a ← s.operand src.bits i
    if h : src.signed = false ∧ a.val.hi < dst.modulus then
      return ⟨.ok (s.write (.reg d) a.val),by
        intro ρ _ mode p i hit act _
        apply tick hit
        simp [BIR.Generic.execute,act,a.property.2,after,start,write_eval,BIR.Generic.write,
          Integer.value,h.1,Integer.encode_nat,Nat.mod_eq_of_lt (E.small ρ h.2)]⟩
    else none
  | .fp d op => do
    let z ← s.floating Γ op
    return ⟨.ok (s.write d z.val op.kill),by
      intro ρ ok mode p i hit act _
      obtain ⟨a,ev,choose⟩ := z.property ρ ok
      rw [after,start,start,write_eval]
      exact .scalar hit act ev choose⟩
  | .guard (.arithmetic d t op i j) tag => s.guardOp Γ o d t op i j tag
  | .jump j => some ⟨.ok (s.jump j),by
    intro ρ _ mode p i hit act _
    apply tick hit
    rw [BIR.Generic.execute,act]; rfl⟩
  | .branch c y n => do
    let x ← s.reg c
    let b ← branch Γ x.val
    return ⟨.ok (s.jump (if b.val then y else n)),by
      intro ρ ok mode p i hit act _
      apply tick hit
      simp only [BIR.Generic.execute,act,x.property,b.property ρ ok]
      cases b.val <;> rfl⟩
  | .ret r => do
    let x ← s.read (.reg r)
    return ⟨.error (.word x.val),by
      intro ρ _ mode p i hit act _
      apply tick hit
      simp only [BIR.Generic.execute,act,x.property]
      rfl⟩
  | .trap k => some ⟨.error (.trap k o),by
    intro ρ _ mode p i hit act atSite
    apply tick hit
    simp only [BIR.Generic.execute,act,atSite,BIR.Generic.terminalExit,after,finish,Result.exit]
    by_cases h : k = 4 <;> simp [h,eval,BIR.Generic.finish]⟩
  | _ => none

def Reaches (p : Code) (Γ : Facts) (s : B) (r : Result) :=
  ∀ ρ, TrueAt Γ ρ → ∀ mode, ∃ (t : B) (n : Nat), Path (Wide p) (s.start ρ mode) (n+1) (t.finish ρ mode r) ∧
    t.id = s.id

def replay (p : Code) (Γ : Facts) : (fuel : Nat) → (s : B) → Build (Reaches p Γ s)
  | 0,_ => none
  | n+1,s => do
    let k : BIR.Generic.Site := ⟨s.id,s.block,s.pc⟩
    match hit : fetch p k with
    | none => none
    | some i =>
      let m ← s.step Γ i.origin i.action
      match e : m.val with
      | .error r => return ⟨r,by
        intro ρ ok mode
        have h := m.property ρ ok mode p i hit rfl rfl
        rw [e] at h
        exact ⟨s,0,.more .nil h,rfl⟩⟩
      | .ok t =>
        if same : t.id = s.id then
          let next ← replay p Γ n t
          return ⟨next.val,by
            intro ρ ok mode
            have h := m.property ρ ok mode p i hit rfl rfl
            rw [e] at h
            obtain ⟨u,j,rest,id⟩ := next.property ρ ok mode
            have path := Ground.join (.more .nil h) rest
            exact ⟨u,1+j,path,id.trans same⟩⟩
        else none

end B
end Oath.Wasm.LLVM
