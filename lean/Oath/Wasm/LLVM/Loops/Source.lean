import Oath.Wasm.LLVM.Loops.Laws

/- Only live inputs are named at a cut. Forgetting a slot does not
   reset it: the entire incoming frame is carried through execution. -/
namespace Oath.Wasm.LLVM.Loops
open BIR (Loc Origin Bounds)
open BIR.Generic (Code Config Instruction Action Integer Datum Values fetch)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure S where
  id : Nat
  block : Nat
  pc : Nat
  get : Loc → Option Cell
  dead : Loc → Bool := fun _ => false

namespace S

def eval (s : S) (r : Model) (old : Values) : BIR.Generic.State :=
  ⟨s.id,⟨s.block,s.pc,fun j => match s.get j with
      | some x => some (x.value r)
      | none => if s.dead j then none else old j⟩,[]⟩

def write (s : S) (d : Loc) (c : Cell) (kill : Option Loc := none) : S :=
  {s with
    pc := s.pc+1
    get := fun j => if j = d then some c else if some j = kill then none else s.get j
    dead := fun j => if some j = kill then true else s.dead j}

def jump (s : S) (j : Nat) := {s with block := j,pc := 0}

theorem wrote (s : S) (d : Loc) (c : Cell) (k : Option Loc) (r : Model) (v : Values) :
    (s.write d c k).eval r v = (s.eval r v).write d (c.value r) k := by
  unfold write eval BIR.Stack.write BIR.Frame.write
  simp only
  congr 2
  funext j
  by_cases a : j = d
  · simp [a]
  · by_cases b : some j = k <;> simp [a,b]

def read (s : S) (j : Loc) : Build fun c : Cell =>
    ∀ r v, (s.eval r v).frame.get j = some (c.value r) :=
  match h : s.get j with
  | some x => some ⟨x,by intro r v; simp [eval,h]⟩
  | none => none

def reg (s : S) (j : Nat) : Build fun x : E =>
    ∀ r v, BIR.Generic.word (s.eval r v) j = some (x.eval r.env) :=
  match h : s.get (.reg j) with
  | some (.scalar x) => some ⟨x,by intro r v; simp [BIR.Generic.word,eval,h,Cell.value]⟩
  | _ => none

def operand (s : S) (j w : Nat) : Build fun x : E =>
    ∀ r v, BIR.Generic.operand (s.eval r v) w j = some (x.eval r.env) := do
  let a ← s.reg j
  if h : a.val.hi < 2^w then return ⟨a.val,by
    intro r v; simp [BIR.Generic.operand,a.property,guard,E.small _ h]⟩
  else none

def start (s : S) (r : Model) (v : Values) (m : BIR.Mode) : Config :=
  (.run (s.eval r v),{memory := .empty,mode := m})

abbrev Move := Except Result S
def after (s : S) (r : Model) (v : Values) (m : BIR.Mode) : Move → Config
  | .ok t => t.start r v m
  | .error a => (.stop (s.eval r v) (a.exit m r.env),
      {memory := BIR.Generic.Memory.empty.unwind,mode := m})

def Rule (s : S) (g : Laws) (o : Origin) (a : Action) (next : Move) :=
  ∀ r, Valid g r → ∀ v m (p : Code) (i : Instruction), i.action = a → i.origin = o →
    BIR.Generic.execute p m (s.eval r v) .empty i =
      .tick (s.after r v m next).1 (s.after r v m next).2.memory

def Guards (s : S) (g : Laws) (c : BIR.Generic.Check) (t : S) :=
  ∀ r, Valid g r → ∀ v, c.eval (s.eval r v) .empty = some (.ok (t.eval r v,.empty))

def load (s : S) (g : Laws) (d slot ix : Nat) (a : BIR.Generic.Shape) :
    Build (s.Guards g (.load d slot ix a)) := do
  let x ← s.read (.slot slot)
  let i ← s.operand ix 64
  let z ← query g (fun
    | .read c j y => if (c,j) = (x.val,i.val) then some y else none
    | _ => none) (.read x.val i.val)
  if small : z.val.hi < 2^a.width then
    let t := s.write (.reg d) (.scalar z.val)
    match eq : x.val with
    | .slice =>
      if ty : a = ⟨32,.slice none⟩ then
        return ⟨t,by
          intro r ok v
          have h := z.property r ok
          simp only [eq,Law.holds] at h
          obtain ⟨lt,len,read⟩ := h
          subst a
          simp [BIR.Generic.Check.eval,BIR.Generic.view,x.property,eq,Cell.value,len,guard,
            i.property,BIR.Generic.readAt,lt,read,show z.val.eval r.env < 4294967296 from
              E.small r.env small,BIR.Generic.write,t,wrote]⟩
      else none
    | .array n ver =>
      if ty : a = ⟨8,.owned n⟩ then
        return ⟨t,by
          intro r ok v
          have h := z.property r ok
          simp only [eq,Law.holds] at h
          obtain ⟨lt,len,read⟩ := h
          subst a
          simp [BIR.Generic.Check.eval,BIR.Generic.view,x.property,eq,Cell.value,len,guard,
            i.property,BIR.Generic.readAt,lt,read,show z.val.eval r.env < 256 from
              E.small r.env small,BIR.Generic.write,t,wrote]⟩
      else none
    | _ => none
  else none

def store (s : S) (g : Laws) (slot ix src : Nat) (a : BIR.Generic.Shape) :
    Build (s.Guards g (.store slot ix src a)) := do
  let x ← s.read (.slot slot)
  let i ← s.operand ix 64
  let y ← s.operand src 8
  match eq : x.val with
  | .array n ver =>
    if ty : a = ⟨8,.owned n⟩ then
      let z ← query g (fun
        | .write size u j e w => if (size,u,j,e) = (n,ver,i.val,y.val) then some w else none
        | _ => none) (.write n ver i.val y.val)
      return ⟨s.write (.slot slot) (.array n z.val),by
        intro r ok v
        obtain ⟨lt,len,write⟩ := z.property r ok
        subst a
        simp [BIR.Generic.Check.eval,BIR.Generic.view,x.property,eq,Cell.value,len,guard,
          i.property,y.property,lt,write,wrote]⟩
    else none
  | _ => none

def guardAt (s : S) (g : Laws) (c : BIR.Generic.Check) : Build (s.Guards g c) :=
  match c with
  | .load d slot i a => s.load g d slot i a
  | .store slot i x a => s.store g slot i x a
  | .arithmetic d t op i j => do
    let x ← s.reg i
    let y ← s.reg j
    if h : x.val.hi < t.modulus ∧ y.val.hi < t.modulus then
      let z ← arith g t op x.val y.val
      return ⟨s.write (.reg d) (.scalar z.val),by
        intro r ok v
        have e := z.property r ok
        rw [Law.holds] at e
        simp [BIR.Generic.Check.eval,x.property,y.property,E.small _ h.1,E.small _ h.2,
          guard,e,Except.map,BIR.Generic.write,wrote,Cell.value]⟩
    else none
  | _ => none

def step (s : S) (g : Laws) (o : Origin) (a : Action) : Build (s.Rule g o a) :=
  match a with
  | .literal d n => some ⟨.ok (s.write (.reg d) (.scalar (.num n))),by
    intro r _ v m p i act _
    simp [BIR.Generic.execute,act,after,start,wrote,BIR.Generic.write,Cell.value,E.eval]⟩
  | .copy d x take => do
    let val ← s.read x
    return ⟨.ok (s.write d val.val (if take then some x else none)),by
      intro r _ v m p i act _
      simp [BIR.Generic.execute,act,val.property,after,start,wrote]⟩
  | .binary d t k i j => do
    let x ← s.reg i
    let y ← s.reg j
    let b ← predOp t k x.val y.val
    let z := reduce g b.val
    return ⟨.ok (s.write (.reg d) (.scalar z.val)),by
      intro r ok v m p i act _
      simp [BIR.Generic.execute,act,x.property,y.property,b.property,z.property r ok,after,
        start,wrote,BIR.Generic.write,Cell.value]⟩
  | .cast d src dst i => do
    let x ← s.operand i src.bits
    let z ← narrow g x.val dst.bits
    if h : src.signed = false then
      return ⟨.ok (s.write (.reg d) (.scalar z.val)),by
        intro r ok v m p i act _
        simp [BIR.Generic.execute,act,x.property,after,start,wrote,BIR.Generic.write,
          Integer.value,h,Integer.encode_nat,Integer.modulus,z.property r ok,Cell.value]⟩
    else none
  | .guard c tag => do
    if h : tag = .proved ∨ tag = .checked then
      let t ← s.guardAt g c
      return ⟨.ok t.val,by
        intro r ok v m p i act _
        rcases h with rfl|rfl <;> simp [BIR.Generic.execute,act,BIR.Generic.checked,
          BIR.Generic.checked.resolve,t.property r ok,after,start]⟩
    else none
  | .length d slot shape => do
    let x ← s.read (.slot slot)
    let n ← query g (fun | .size e => some e | _ => none) .size
    if h : shape = some ⟨32,.slice none⟩ ∧ x.val = .slice then
      return ⟨.ok (s.write (.reg d) (.scalar n.val)),by
        intro r ok v m p i act _
        obtain ⟨size,len⟩ := n.property r ok
        simp [BIR.Generic.execute,act,after,start,wrote,BIR.Generic.view,x.property,h.1,h.2,
          Cell.value,guard,len,BIR.Generic.write]
        rw [size]⟩
    else none
  | .fill d n i 8 => do
    let x ← s.operand i 8
    let z ← query g (fun
      | .init size e v => if (size,e) = (n,x.val) then some v else none
      | _ => none) (.init n x.val)
    if h : n < 2^64 then
      return ⟨.ok (s.write (.reg d) (.array n z.val)),by
        intro r ok v m p i act _
        have e := z.property r ok
        rw [Law.holds] at e
        simp [BIR.Generic.execute,act,after,start,wrote,BIR.Generic.initializer,guard,h,
          x.property,Cell.value,e]⟩
    else none
  | .jump j => some ⟨.ok (s.jump j),by
    intro r _ v m p i act _
    rw [BIR.Generic.execute,act]; rfl⟩
  | .branch c y n => do
    let x ← s.reg c
    let b ← test g x.val
    if h : x.val.hi ≤ 1 then
      return ⟨.ok (s.jump (if b.val then y else n)),by
        intro r ok v m p i act _
        simp only [BIR.Generic.execute,act,x.property]
        have le := Nat.le_trans (x.val.bound r.env) h
        rw [← b.property r ok]
        rcases Nat.eq_zero_or_pos (x.val.eval r.env) with e|e
        · rw [e]; rfl
        · rw [Nat.le_antisymm le e]; rfl⟩
    else none
  | .ret j => do
    let x ← s.read (.reg j)
    match h : x.val with
    | .scalar e => return ⟨.error (.word e),by
      intro r _ v m p i act _
      simp only [BIR.Generic.execute,act,x.property,h]; rfl⟩
    | _ => none
  | .trap k => some ⟨.error (.trap k o),by
    intro r _ v m p i act org
    simp only [BIR.Generic.execute,act,org,BIR.Generic.terminalExit,after,Result.exit]
    by_cases h : k = 4 <;> simp [h,eval,BIR.Generic.finish]⟩
  | _ => none

def PathTo (p : Code) (g : Laws) (s : S) (a : S × Option Result) :=
  ∀ r, Valid g r → ∀ v mode, ∃ n, Ground.Path (Tick p) (s.start r v mode) (n+1)
    (a.1.after r v mode (a.2.elim (.ok a.1) .error))

def walk (p : Code) (g : Laws) (cut : Option Nat) :
    Nat → (s : S) → Build (PathTo p g s)
  | 0,_ => none
  | fuel+1,s => do
    match hit : fetch p ⟨s.id,s.block,s.pc⟩ with
    | none => none
    | some i =>
      let a ← s.step g i.origin i.action
      have e : ∀ r, Valid g r → ∀ v mode, Tick p (s.start r v mode) (s.after r v mode a.val) := by
        intro r ok v mode
        have atSite : fetch p (BIR.Generic.point (s.eval r v)) = some i := hit
        have step : BIR.Generic.dispatch p (.run (s.eval r v),{memory := .empty,mode}) =
            .tick (s.after r v mode a.val).1 (s.after r v mode a.val).2.memory := by
          rw [BIR.Generic.dispatch,atSite]
          exact a.property r ok v mode p i rfl rfl
        rw [Tick,start,advance,step]
        cases a.val <;> rfl
      match h : a.val with
      | .error x => return ⟨(s,some x),by
        rw [h] at e; exact fun r ok v mode => ⟨0,.more .nil (e r ok v mode)⟩⟩
      | .ok t =>
        if cut = some t.block ∧ t.pc = 0 then return ⟨(t,none),by
          rw [h] at e; exact fun r ok v mode => ⟨0,.more .nil (e r ok v mode)⟩⟩
        else
          let b ← walk p g cut fuel t
          return ⟨b.val,by
            rw [h] at e
            intro r ok v mode
            obtain ⟨n,k⟩ := b.property r ok v mode
            have path := Ground.join (.more .nil (e r ok v mode)) k
            exact ⟨1+n,path⟩⟩

end S
end Oath.Wasm.LLVM.Loops
