import Oath.Wasm.LLVM.Optimized.Integer

/- The symbolic stack has the linked machine's exact slot map, suspended
   call instruction, destination and loan stack. Only by-value words may
   cross a call boundary. Owned arrays are local persistent values. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR (Loc Origin Bounds)
open BIR.Generic (Datum Config Wide Code Integer Instruction Action fetch)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

inductive Slot where
  | word (x : E)
  | array (a : Buffer)

def Slot.eval (ρ : Env) : Slot → Datum
  | .word x => .word (x.eval ρ)
  | .array a => .owned 8 a.len (a.data ρ)

abbrev StackIR := BIR.Stack Slot

namespace StackIR

def toFrame (ρ : Env) (s : BIR.Frame Slot) : BIR.Frame Datum :=
  ⟨s.block,s.pc,fun j => (s.get j).map (Slot.eval ρ)⟩

def toSaved (ρ : Env) (s : BIR.Saved Slot) : BIR.Saved Datum := ⟨s.id,toFrame ρ s.frame,s.dst⟩

def eval (s : StackIR) (ρ : Env) : BIR.Generic.State :=
  ⟨s.id,toFrame ρ s.frame,s.saved.map (toSaved ρ)⟩

def initial (a : ABI) : StackIR :=
  ⟨a.id,⟨0,0,fun j => (a.src.get j).map Slot.word⟩,[]⟩

theorem beginCall (a : ABI) (ρ : Env) : eval (initial a) ρ = a.src.eval ρ := by
  simp only [initial,eval,toFrame,B.eval,Option.map_map]; rfl

theorem wrote (s : BIR.Frame Slot) (ρ : Env) (d : Loc) (v : Slot) (k : Option Loc) :
    toFrame ρ (s.write d v k) = (toFrame ρ s).write d (v.eval ρ) k := by
  unfold toFrame BIR.Frame.write
  simp only
  congr 1
  funext j
  split <;> first | rfl | split <;> rfl

theorem write_eval (s : StackIR) (ρ : Env) (d : Loc) (v : Slot) (k : Option Loc) :
    eval (s.write d v k) ρ = (eval s ρ).write d (v.eval ρ) k := by
  simp only [eval,BIR.Stack.write,wrote]

def read (s : StackIR) (j : Loc) : Build fun v : Slot =>
    ∀ ρ, (eval s ρ).frame.get j = some (v.eval ρ) :=
  match h : s.frame.get j with
  | none => none
  | some v => some ⟨v,by intro ρ; simp [eval,toFrame,h]⟩

def word (s : StackIR) (j : Loc) : Build fun x : E =>
    ∀ ρ, (eval s ρ).frame.get j = some (.word (x.eval ρ)) :=
  match h : s.frame.get j with
  | some (.word x) => some ⟨x,by intro ρ; simp [eval,toFrame,h,Slot.eval]⟩
  | _ => none

def reg (s : StackIR) (i : Nat) : Build fun x : E =>
    ∀ ρ, BIR.Generic.word (eval s ρ) i = some (x.eval ρ) := do
  let x ← word s (.reg i)
  return ⟨x.val,by intro ρ; rw [BIR.Generic.word,x.property]; rfl⟩

def operand (s : StackIR) (i w : Nat) : Build fun x : E =>
    x.hi < 2^w ∧ ∀ ρ, BIR.Generic.operand (eval s ρ) w i = some (x.eval ρ) := do
  let x ← reg s i
  if h : x.val.hi < 2^w then
    return ⟨x.val,h,by intro ρ; simp [BIR.Generic.operand,x.property,guard,E.small ρ h]⟩
  else none

def bind (s : StackIR) : (xs : List BIR.Generic.Binding) → Build fun a : Loc → Option Slot =>
    ∀ ρ, BIR.Generic.bindArgs (eval s ρ) xs = some (fun j => (a j).map (Slot.eval ρ))
  | [] => some ⟨fun _ => none,fun _ => rfl⟩
  | x::xs => do
    match ty : x.type with
    | .leaf (.word w) =>
      let a ← word s x.src
      let b ← bind s xs
      if h : x.path = [] ∧ a.val.hi < 2^w ∧ (b.val (.slot x.slot)).isNone then
        return ⟨fun j => if j = .slot x.slot then some (.word a.val) else b.val j,by
          intro ρ
          have accept : x.type.accepts (.word (a.val.eval ρ)) := by
            rw [ty]; exact decide_eq_true (E.small ρ h.2.1)
          simp only [BIR.Generic.bindArgs,BIR.Generic.projectField,h.1,a.property,
            BIR.Generic.Datum.readPath,accept,guard,b.property,Option.isNone_iff_eq_none.mp h.2.2,
            Option.map_none,Option.isNone_none,ite_true,Bind.bind,pure,Option.bind]
          congr 1
          funext j; split <;> rfl⟩
      else none
    | _ => none

def config (s : StackIR) (m : BIR.Generic.Memory) (ρ : Env) (mode : BIR.Mode) : Config :=
  (.run (eval s ρ),{memory := m,mode})

inductive Next where
  | step (s : StackIR) (m : BIR.Generic.Memory)
  | done (r : Result)
  | split (q : E × Nat)

def after (s : StackIR) (m : BIR.Generic.Memory) (ρ : Env) (mode : BIR.Mode) : Next → Config
  | .step t u => config t u ρ mode
  | .done z => (.stop (eval s ρ) (z.exit mode ρ),{mode,memory := m.unwind})
  | .split _ => config s m ρ mode

def Next.commits : Next → Bool | .split _ => false | _ => true

def Rule (g : Cuts) (s : StackIR) (m : BIR.Generic.Memory) (o : Origin) (a : Action) (v : Next) :=
  v.commits → ∀ ρ, On g ρ → ∀ (mode : BIR.Mode) (p : Code) (i : Instruction),
    i.action = a → i.origin = o → BIR.Generic.execute p mode (eval s ρ) m i =
      .tick (after s m ρ mode v).1 (after s m ρ mode v).2.memory

def arithmetic (g : Cuts) (s : StackIR) (m : BIR.Generic.Memory) (o : Origin) (d : Nat)
    (t : Integer) (op : BIR.Generic.Arithmetic) (i j : Nat) (tag : Bounds) :
    Build (Rule g s m o (.guard (.arithmetic d t op i j) tag)) := do
  let x ← reg s i
  let y ← reg s j
  if raw : x.val.hi < t.modulus ∧ y.val.hi < t.modulus then
    match arithRule g t op x.val y.val with
    | none =>
      let .num n := y.val | none
      guard (op = .add)
      return ⟨.split (splitAt x.val (t.modulus-n)),by intro h; contradiction⟩
    | some a =>
      match eq : a.val with
      | .ok z =>
        if h : tag = .proved ∨ tag = .checked then
          return ⟨.step (s.write (.reg d) (.word z)) m,by
            intro _ ρ ok mode p inst act _
            have ev := a.property ρ ok
            rw [eq] at ev
            rcases h with rfl|rfl <;>
              simp [BIR.Generic.execute,act,BIR.Generic.checked,BIR.Generic.checked.resolve,
                BIR.Generic.Check.eval,x.property,y.property,guard,E.small ρ raw.1,E.small ρ raw.2,
                ev,Except.map,after,config,write_eval,BIR.Generic.write,Slot.eval]⟩
        else none
      | .error k =>
        if h : tag = .checked ∧ k ≠ 4 then
          return ⟨.done (.trap k o),by
            intro _ ρ ok mode p inst act org
            have ev := a.property ρ ok
            rw [eq] at ev
            simp [BIR.Generic.execute,act,h.1,h.2,BIR.Generic.checked,BIR.Generic.checked.resolve,
              BIR.Generic.Check.eval,x.property,y.property,guard,E.small ρ raw.1,E.small ρ raw.2,
              ev,Except.map,after,BIR.Generic.finish,org,Result.exit]⟩
        else none
  else none

def arrayRule (g : Cuts) (s : StackIR) (m : BIR.Generic.Memory) (c : BIR.Generic.Check) :
    Build fun t : StackIR => ∀ ρ, On g ρ → c.eval (eval s ρ) m = some (.ok (eval t ρ,m)) :=
  match c with
  | .load d slot ix shape => do
    let a ← read s (.slot slot)
    let i ← operand s ix 64
    match eq : a.val with
    | .array b =>
      let inRange ← limit g i.val b.len
      if h : shape = ⟨8,.owned b.len⟩ ∧ b.len < 2^64 then
        return ⟨s.write (.reg d) (.word (b.get i.val)),by
          intro ρ ok
          have small := E.small ρ (b.fit i.val)
          rw [b.correct] at small
          simp [BIR.Generic.Check.eval,BIR.Generic.view,a.property,eq,Slot.eval,h.1,h.2,guard,
            i.property.2,BIR.Generic.readAt,inRange.down ρ ok,small,BIR.Generic.write,
            write_eval,b.correct]⟩
      else none
    | _ => none
  | .store slot ix j shape => do
    let a ← read s (.slot slot)
    let i ← operand s ix 64
    let y ← operand s j 8
    match eq : a.val with
    | .array b =>
      let inRange ← limit g i.val b.len
      if h : shape = ⟨8,.owned b.len⟩ ∧ b.len < 2^64 then
        return ⟨s.write (.slot slot) (.array (b.save i.val y.val y.property.1)),by
          intro ρ ok
          simp [BIR.Generic.Check.eval,BIR.Generic.view,a.property,eq,Slot.eval,h.1,h.2,guard,
            i.property.2,y.property.2,inRange.down ρ ok,write_eval,Buffer.save]⟩
      else none
    | _ => none
  | _ => none

def step (g : Cuts) (s : StackIR) (m : BIR.Generic.Memory) (o : Origin) (a : Action) :
    Build (Rule g s m o a) :=
  match a with
  | .literal d n => some ⟨.step (s.write (.reg d) (.word (.num n))) m,by
    intro _ ρ _ mode p i act _
    rw [BIR.Generic.execute,act,after,config,write_eval]; rfl⟩
  | .copy d j take => do
    let x ← read s j
    return ⟨.step (s.write d x.val (if take then some j else none)) m,by
      intro _ ρ _ mode p i act _
      simp [BIR.Generic.execute,act,x.property,after,config,write_eval]⟩
  | .binary d t k i j => do
    let x ← reg s i
    let y ← reg s j
    let z ← Loops.predOp t k x.val y.val
    let v := simplify g z.val
    return ⟨.step (s.write (.reg d) (.word v.val)) m,by
      intro _ ρ ok mode p inst act _
      simp [BIR.Generic.execute,act,x.property,y.property,z.property,v.property ρ ok,
        after,config,write_eval,BIR.Generic.write,Slot.eval]⟩
  | .cast d src dst i => do
    let x ← operand s i src.bits
    if h : src.signed = false ∧ x.val.hi < dst.modulus then
      return ⟨.step (s.write (.reg d) (.word x.val)) m,by
        intro _ ρ _ mode p inst act _
        simp [BIR.Generic.execute,act,x.property.2,after,config,write_eval,BIR.Generic.write,
          Slot.eval,Integer.value,h.1,Integer.encode_nat,Nat.mod_eq_of_lt (E.small ρ h.2)]⟩
    else none
  | .guard (.arithmetic d t op i j) tag => arithmetic g s m o d t op i j tag
  | .guard c tag => do
    let v ← arrayRule g s m c
    if h : tag = .checked ∨ tag = .proved then
      return ⟨.step v.val m,by
        intro _ ρ ok mode p i act _
        rcases h with rfl|rfl <;> simp [BIR.Generic.execute,act,BIR.Generic.checked,
          BIR.Generic.checked.resolve,v.property ρ ok,after,config]⟩
    else none
  | .fill d n i 8 => do
    let x ← operand s i 8
    if h : n < 2^64 then
      return ⟨.step (s.write (.reg d) (.array (.fill n x.val x.property.1))) m,by
        intro _ ρ _ mode p inst act _
        simp [BIR.Generic.execute,act,after,config,write_eval,BIR.Generic.initializer,guard,h,
          x.property.2,Slot.eval,Buffer.fill]⟩
    else none
  | .jump j => some ⟨.step (s.goto j) m,by
    intro _ ρ _ mode p i act _; rw [BIR.Generic.execute,act]; rfl⟩
  | .branch c y n => do
    let x ← reg s c
    match decideTest g x.val with
    | none => return ⟨.split (← ask x.val),by intro h; contradiction⟩
    | some b =>
      if h : x.val.hi ≤ 1 then
        return ⟨.step (s.goto (if b.val then y else n)) m,by
          intro _ ρ ok mode p i act _
          simp only [BIR.Generic.execute,act,x.property]
          rw [← b.property ρ ok]
          rcases Nat.eq_zero_or_pos (x.val.eval ρ) with e|e
          · rw [e]; rfl
          · rw [Nat.le_antisymm (Nat.le_trans (x.val.bound ρ) h) e]; rfl⟩
      else none
  | .direct d _ id xs _ => do
    let a ← bind s xs
    return ⟨.step ⟨id,⟨0,0,a.val⟩,⟨s.id,s.frame,d⟩::s.saved⟩ m.enter,by
      intro _ ρ _ mode p i act _
      simp only [BIR.Generic.execute,act,a.property]; rfl⟩
  | .ret r => do
    let x ← word s (.reg r)
    match eq : s.saved with
    | [] =>
      return ⟨.done (.word x.val),by
        intro _ ρ _ mode p i act _
        have nil : (eval s ρ).saved = [] := by simp [eval,eq]
        simp only [BIR.Generic.execute,act,x.property,nil]; rfl⟩
    | k::ks =>
      return ⟨.step (k.resume ks (.word x.val)) m.leave,by
        intro _ ρ _ mode p i act _
        have more : (eval s ρ).saved = toSaved ρ k :: ks.map (toSaved ρ) := by simp [eval,eq]
        simp only [BIR.Generic.execute,act,x.property,more]
        simp only [after,config,BIR.Saved.resume,eval,wrote]
        rfl⟩
  | .trap k =>
    if h : k ≠ 4 ∨ s.saved.isEmpty then some ⟨.done (.trap k o),by
      intro _ ρ _ mode p i act org
      by_cases a : k = 4
      · have nil := List.isEmpty_iff.mp (h.resolve_left (fun f => f a))
        simp [BIR.Generic.execute,act,org,a,BIR.Generic.terminalExit,BIR.Generic.finish,eval,
          nil,after,Result.exit]
      · simp [BIR.Generic.execute,act,org,a,BIR.Generic.terminalExit,BIR.Generic.finish,
          after,Result.exit]⟩
    else none
  | _ => none

end StackIR
end Oath.Wasm.LLVM.Optimized
