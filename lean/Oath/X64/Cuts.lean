import Oath.X64.Structural

/- A cut is the first machine instruction of a BIR row. Calls suspend
   the continuation at that row; their argument moves, CALL, prologue
   and parameter moves are all in the same interval. A trap can traverse
   several return sequences without executing another source row. -/
namespace Oath.X64.Structural
open Oath.BIR (Loc)
open Oath.BIR.Generic (Config Site Datum)
set_option backward.match.sparseCases false

-- Only deterministic packet ticks belong to this fragment. In
-- particular, no answer to an open request is chosen by the emitter.
def sourceStep (p : Program) : Config → Option Config
  | (.stop ..,_) => none
  | (.run s,w) =>
    match (BIR.Generic.dispatch p.code (.run s,w) : BIR.Generic.Packets.Op (.run s)) with
    | .tick c m => some (c,{w with memory := m})
    | _ => none

abbrev Source (p : Program) := BIR.Generic.Step (BIR.Generic.dispatch p.code)

theorem tick (ok : sourceStep p i = some j) : Ground.must (Source p) i (· = j) := by
  rcases i with ⟨c,w⟩
  cases c with
  | run s =>
    rw [sourceStep] at ok
    split at ok
    · next c m e =>
      cases ok
      unfold Ground.must Source BIR.Generic.Step
      rw [e]
      exact ⟨⟨_,(),rfl⟩,fun _ ⟨_,eq⟩ => eq.symm⟩
    all_goals contradiction
  | stop => contradiction

-- Origins remain in the full source configuration. Only these two
-- terminal forms have a scalar ABI observation. A proof gap, denial or
-- unsupported operation cannot be reclassified as a runtime trap.
-- Keep the BIR ordinal here. The exit checks both RDX and the inverse
-- mapping of the public TLS code against this same outcome.
def observe : Config → Option Outcome
  | (.stop _ (.returned (.word v)),_) => some (.normal v)
  | (.stop _ (.trap k ..),_) => some (.trap k)
  | _ => none

theorem terminal (ok : observe i = some o) : ¬ Source p i j := by
  rcases i with ⟨c,w⟩
  cases c with
  | run => contradiction
  | stop => rintro ⟨reply,_⟩; exact Empty.elim reply

def exactStep (m : Machine) : Option Machine :=
  match m.issue with
  | .ok (.exact out) => some out
  | _ => none

theorem instruction (ok : exactStep m = some out) :
    Ground.must Machine.Step m (· = out) := by
  unfold exactStep at ok
  split at ok
  · next h => cases ok; exact Machine.step_sound h
  · contradiction

structure Image where
  program : Program
  base : Nat
  code : Text
  tls : TrapSlots
  start : Machine
  stop : Nat

def Image.label (e : Image) (pc : Nat) : Option Label :=
  (e.code.listing.symbols.find? fun l => l.2 == pc).map Prod.fst

def Image.site (e : Image) (pc : Nat) : Option Site :=
  match e.label pc with
  | some (.site k) => some k
  | _ => none

def Image.handler (e : Image) (f : Proc) : Wrapper := ⟨f.frame e.program,e.tls⟩

-- A scalar activation uses no nonvolatile scratch registers. Thus the
-- entire spill interval in Frame.Compliant is the return slot itself.
structure Activation where
  fn : Proc
  initial : Machine
  alloc : Probe.Allocation

def Activation.intact (a : Activation) (p : Program) (m : Machine) : Bool :=
  let slot := a.alloc.bottom+(a.fn.frame p).locals
  decide (m.core.regs.read GP.rsp = some a.alloc.bottom) &&
    m.mxcsr/64 == a.initial.mxcsr/64 &&
    decide (m.core.mem.load slot 8 = a.alloc.mem.load slot 8) &&
    a.initial.core.regs.preserved m.core.regs

theorem compliant {a : Activation} (ok : a.intact p m = true) :
    (a.fn.frame p).Compliant a.initial a.alloc m := by
  simp only [Activation.intact,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,?_,?_⟩
  · intro addr lo hi
    have eq := Nat.le_antisymm hi lo
    rw [eq]
    exact ok.1.2
  · intro i saved _
    obtain ⟨_,start,last⟩ := Regs.callee_saved ok.2 saved
    exact last.trans start.symm

def locations (f : Proc) : List Loc :=
  (List.range f.slots.length).map Loc.slot ++ (List.range f.regs.length).map Loc.reg

-- A killed location imposes no bits. Every live word, including one
-- suspended across a recursive call, is read from the current memory.
def Activation.words (a : Activation) (p : Program) (m : ByteMap)
    (get : BIR.Generic.Values) : Bool :=
  (locations a.fn).all fun l => match get l with
    | none => true
    | some (.word v) => decide (m.load (a.alloc.bottom+a.fn.offset p l) 8 = some v)
    | _ => false

theorem live_word {a : Activation} {get : BIR.Generic.Values}
    (ok : a.words p m get = true) (mem : l ∈ locations a.fn)
    (read : get l = some (.word v)) :
    m.load (a.alloc.bottom+a.fn.offset p l) 8 = some v := by
  have hit := List.all_eq_true.mp ok l mem
  rw [read] at hit
  exact of_decide_eq_true hit

-- The saved call instruction identifies the exact continuation. Check
-- that its address is still in the child's return slot at every cut.
def suspended (e : Image) (m : ByteMap) (child : Activation) :
    List Activation → List (BIR.Saved Datum) → Bool
  | [],[] => true
  | a::as,c::cs =>
    let slot := child.alloc.bottom+(child.fn.frame e.program).locals
    let key := Label.resume ⟨c.id,c.frame.block,c.frame.pc⟩
    a.fn.id == c.id && slot+8 == a.alloc.bottom &&
      (m.load slot 8).any (fun pc => decide (e.label pc = some key)) &&
      a.words e.program m c.frame.get && suspended e m a as cs
  | _,_ => false

theorem continuation (ok : suspended e m a (b::bs) (c::cs) = true) :
    ∃ pc, m.load (a.alloc.bottom+(a.fn.frame e.program).locals) 8 = some pc ∧
      e.label pc = some (.resume ⟨c.id,c.frame.block,c.frame.pc⟩) ∧
      a.alloc.bottom+(a.fn.frame e.program).locals+8 = b.alloc.bottom ∧
      b.fn.id = c.id ∧ b.words e.program m c.frame.get = true ∧ suspended e m b bs cs = true := by
  simp only [suspended,Bool.and_eq_true,Nat.beq_eq_true_eq] at ok
  obtain ⟨pc,read,resume⟩ := (Option.any_eq_true _ _).mp ok.1.1.2
  exact ⟨pc,read,of_decide_eq_true resume,ok.1.1.1.2,ok.1.1.1.1,ok.1.2,ok.2⟩

def cut (e : Image) (m : Machine) (xs : List Activation) (i : Config) (k : Site) : Bool :=
  match xs,i.1 with
  | a::rest,.run s =>
    decide (BIR.Generic.point s = k) && a.fn.id == k.definition && a.intact e.program m &&
      a.words e.program m.core.mem s.frame.get && suspended e m.core.mem a rest s.saved
  | _,_ => false

theorem at_site (ok : cut e m xs i k = true) :
    ∃ a rest s, xs = a::rest ∧ i.1 = .run s ∧ BIR.Generic.point s = k ∧
      a.fn.id = k.definition ∧ (a.fn.frame e.program).Compliant a.initial a.alloc m ∧
      a.words e.program m.core.mem s.frame.get = true ∧ suspended e m.core.mem a rest s.saved = true := by
  rcases i with ⟨c,w⟩
  cases xs with
  | nil => cases c <;> contradiction
  | cons a rest =>
    cases c with
    | stop => contradiction
    | run s =>
      simp only [cut,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at ok
      exact ⟨a,rest,s,rfl,rfl,ok.1.1.1.1,ok.1.1.1.2,compliant ok.1.1.2,ok.1.2,ok.2⟩

-- R10 carries the resolved address of __blood_trap_code. Reserve the
-- whole frame before accepting even the first precondition check.
def openFrame (e : Image) (m : Machine) (fn : Nat) : Option Activation := do
  let f ← e.program.find fn
  let ent ← (e.handler f).enter m
  guard (m.core.regs.read GP.r10 = some (e.tls.block.base+e.tls.code))
  return ⟨f,m,ent.allocation⟩

theorem opened (ok : openFrame e m fn = some a) :
    a.initial = m ∧ e.program.find fn = some a.fn ∧
    (a.fn.frame e.program).prologue m = some a.alloc ∧
    a.alloc.bottom%16 = 0 ∧ SysV.beforeCall a.alloc.bottom = true ∧
    m.core.regs.read GP.r10 = some (e.tls.block.base+e.tls.code) := by
  obtain ⟨f,find,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ent,entry,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h
  · next addr =>
    cases h
    obtain ⟨alloc,align,_⟩ := Wrapper.entry_sound entry
    exact ⟨rfl,find,alloc,alignment (f := f) (p := e.program) alloc,align,addr⟩
  · contradiction

def arguments (f : Proc) (m : Machine) (args : List Nat) : Bool :=
  f.params.length == args.length && (f.params.zip args).zipIdx.all fun ((slot,v),i) =>
    (f.width (.slot slot)).any fun w =>
      let raw := match BIR.Generic.V31.nth SysV.integers i with
        | some r => m.core.regs.read r
        | none => (m.core.regs.read GP.rsp).bind fun sp => m.core.mem.load (sp+8+8*(i-6)) 8
      v < 2^w && raw.any (fun n => n%2^w == v)

def initial (f : Proc) (args : List Nat) : Config :=
  let get : BIR.Generic.Values := fun
    | .slot i => ((f.params.zip args).lookup i).map Datum.word
    | .reg _ => none
  (.run ⟨f.id,⟨0,0,get⟩,[]⟩,{memory := .empty,mode := .frozen})

end Oath.X64.Structural
