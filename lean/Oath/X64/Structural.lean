import Oath.X64.Scalar
import Oath.BIR.Generic.ReleaseDomain

/- A flat linked Code can be in any physical order. Every edge names
   a definition and a site, including the continuation of a direct call.
   The entry selected by the module is always at offset zero. -/
namespace Oath.X64.Structural
open Oath.BIR (Loc)
open Oath.BIR.Generic
set_option backward.match.sparseCases false

structure Proc where
  id : Nat
  params : List Nat
  slots : List Nat
  regs : List Nat
  result : Nat

structure Program where
  entry : Nat
  functions : List Proc
  code : Code

def Program.find (p : Program) (id : Nat) := p.functions.find? (fun f => f.id == id)

def Proc.width (f : Proc) : Loc → Option Nat
  | .reg i => V31.nth f.regs i
  | .slot i => V31.nth f.slots i

def Program.ofModule (m : V31.Module) : Option Program := do
  let width : Nat → Option Nat := fun i => do
    match ← V31.nth m.types i with
    | .unit => return 0
    | .boolean => return 1
    | .number t => guard (scalar t.bits); return t.bits
    | _ => none
  let defs ← m.frames.mapM fun block => do
    let f := block.fn
    let slots ← f.slots.mapM fun slot => width slot.ty
    let regs ← f.regs.mapM width
    return Proc.mk f.id (f.params.map (·.slot)) slots regs (← width f.result)
  return ⟨m.entry,defs,m.image.code⟩

def Program.read (bytes : V31.Bytes) : Option Program := do
  let m ← V31.decodeModule bytes
  guard (m.target = BIR.Opt.Release.Platform.linux.name)
  ofModule m

theorem linked (ok : Program.read bytes = some p) :
    ∃ image, V31.decode bytes = some image ∧
      image.target = BIR.Opt.Release.Platform.linux.name ∧
      p.entry = image.entry ∧ p.code = image.code := by
  obtain ⟨m,read,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at h
  split at h
  · next target =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨m.image,Option.map_eq_some_iff.mpr ⟨_,read,rfl⟩,target,rfl,rfl⟩
  · contradiction

-- Reserve the outgoing stack arguments at the bottom. They are below
-- every local, so argument permutations read an intact caller frame.
def Program.outgoing (p : Program) :=
  p.functions.foldl (fun n f => max n (f.params.length-6)) 0

def Proc.cells (f : Proc) (p : Program) := p.outgoing + f.slots.length + f.regs.length

def Proc.offset (f : Proc) (p : Program) (l : Loc) :=
  8*(p.outgoing + match l with
    | .slot i => i
    | .reg i => f.slots.length+i)

def Proc.frame (f : Proc) (p : Program) : Frame :=
  ⟨[],8+16*(f.cells p / 2)⟩

theorem room (f : Proc) (p : Program) :
    8*f.cells p ≤ (f.frame p).locals ∧ (f.frame p).locals%16 = 8 := by
  have le : f.cells p % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bound := Nat.add_le_add_right le (2*(f.cells p / 2))
  rw [Nat.mod_add_div] at bound
  refine ⟨?_,Nat.add_mul_mod_self_left 8 16 _⟩
  have h := Nat.mul_le_mul_left 8 bound
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at h
  exact h

theorem alignment {f : Proc} (ok : (f.frame p).prologue s = some a) :
    a.bottom%16 = 0 := by
  obtain ⟨sp,_,_,ready,_,_,_,top⟩ := Frame.prologue_sound ok
  simp only [SysV.ready,SysV.aligned,Bool.and_eq_true,Nat.beq_eq_true_eq] at ready
  have eq := ready.1.1.1.2
  change a.bottom+(8+16*(f.cells p / 2)) = sp at top
  rw [← top,← Nat.add_assoc,Nat.add_mul_mod_self_left] at eq
  rw [← Nat.add_mod_right a.bottom 16,← Nat.add_assoc a.bottom 8 8,Nat.add_mod,eq]

def reserve (n : Nat) : Asm :=
  let down := fun size => modReg 0x81 5 4 [0x48] size
  let touch := Part.fixed (field [0x48] 0xc7 ⟨0,0,4⟩ 0 0 ⟨0,4,4⟩)
  (List.replicate (n/Probe.page) [down Probe.page,touch]).flatten ++ [down (n%Probe.page)]

def entry (p : Program) (f : Proc) : Option Asm := do
  let n := (f.frame p).locals
  guard (n+8+8*p.outgoing < 2^31 && scalar f.result)
  guard (f.params.eraseDups.length == f.params.length)
  let args ← f.params.zipIdx.mapM fun (slot,i) => do
    let w ← f.width (.slot slot)
    guard (scalar w)
    let get := match V31.nth SysV.integers i with
      | some r => modReg 0x89 (r.val%8) 0 [if r.val < 8 then 0x48 else 0x4c]
      | none => load 0 (n+8+8*(i-6))
    return [get] ++ narrow w ++ [save 0 (f.offset p (.slot slot))]
  -- Reset the resolved trap slot after probing and before any guard.
  let clear := Part.fixed (field [0x41] 0xc7 ⟨0,0,2⟩)
  return [.mark (.entry f.id)] ++ reserve n ++ [clear] ++ args.flatten ++
    [jump (.site ⟨f.id,0,0⟩)]

def argument (p : Program) (f g : Proc) (bs : List BIR.Generic.Binding) (slot i : Nat) : Option Asm := do
  let b ← bs.find? fun b => b.slot == slot
  let .leaf (.word w) := b.type | none
  guard (b.path.isEmpty && scalar w && g.width (.slot slot) == some w && f.width b.src == some w)
  let off := f.offset p b.src
  match V31.nth SysV.integers i with
  | some r => return [load r.val off]
  | none => return [load 0 off,save 0 (8*(i-6))]

def raise (fn tag : Nat) : Asm := [mov 0 0,mov 2 (Trap.code tag),jump (.leave fn)]

-- The internal SysV pair is (word, one-based code). R10 is the static
-- chain register, carrying the address of this thread's 32-bit trap
-- slot supplied by the enclosing runtime. All internal calls keep R10.
-- Propagating a trap skips the caller's result store and continuation.
def leave (p : Program) (f : Proc) : Asm :=
  let faults := [0,1,2].flatMap fun tag => Part.mark (.fault f.id tag) :: raise f.id tag
  faults ++ [.mark (.leave f.id),.fixed (field [0x41] 0x89 ⟨0,2,2⟩),
    modReg 0x81 0 4 [0x48] (f.frame p).locals,.fixed (field [] 0xc3)]

def row (p : Program) (f : Proc) (k : Site) (a : Action) : Option Asm := do
  let dst := fun block => Label.site ⟨k.definition,block,0⟩
  let next := jump (.site {k with pc := k.pc+1})
  let off := f.offset p
  let has := fun l w => f.width l == some w
  let loadReg := fun r x => load r (off (.reg x))
  let write := fun d body => body ++ [save 0 (off (.reg d)),next]
  let literal := fun d v => do
    let w ← f.width (.reg d)
    guard ((w == 0 || scalar w) && v < 2^w)
    return write d [mov 0 v]
  match a with
  | .literal d v => literal d v
  | .baked d init =>
    let some (.word v) := init.eval | none
    literal d v
  | .copy d x _ =>
    let w ← f.width x
    guard (has d w)
    return [load 0 (off x),save 0 (off d),next]
  | .drop slot =>
    guard (f.width (.slot slot)).isSome
    return [next]
  | .cast d src dest x =>
    guard (scalar src.bits && scalar dest.bits && has (.reg x) src.bits &&
      has (.reg d) dest.bits && !(src.bits == 1 && src.signed))
    return write d ([loadReg 0 x] ++ (if src.signed then extend src.bits 0 else []) ++ narrow dest.bits)
  | .complement d w x =>
    guard (scalar w && has (.reg x) w && has (.reg d) w)
    return write d ([loadReg 0 x,modReg 0xf7 2 0] ++ narrow w)
  | .negWrap d t x =>
    guard (scalar t.bits && has (.reg x) t.bits && has (.reg d) t.bits)
    return write d ([loadReg 0 x,modReg 0xf7 3 0] ++ narrow t.bits)
  | .binary d t tag x y =>
    guard (has (.reg x) t.bits && has (.reg y) t.bits &&
      has (.reg d) (if 21 ≤ tag && tag ≤ 26 then 1 else t.bits))
    return write d ([loadReg 0 x,loadReg 1 y] ++ (← binary k t tag))
  | .guard (.arithmetic d t op x y) mode =>
    guard (scalar t.bits && t.bits != 1 && has (.reg x) t.bits && has (.reg y) t.bits &&
      has (.reg d) t.bits && !(mode matches .indexMax _))
    return write d ([loadReg 0 x,loadReg 1 y] ++ arithmetic k t op true)
  | .jump block => return [jump (dst block)]
  | .branch c yes no =>
    guard (has (.reg c) 1)
    return [loadReg 0 c,modReg 0x85 0 0,whenCC 5 (dst yes),jump (dst no)]
  | .switch x cases fallback =>
    let w ← f.width (.reg x)
    guard (scalar w && cases.all fun (value,_) => value < 2^w)
    let arms := cases.flatMap fun (v,b) => [mov 1 v,modReg 0x39 1 0,whenCC 4 (dst b)]
    return [loadReg 0 x] ++ arms ++ [jump (dst fallback)]
  | .direct d w callee bs _ =>
    let g ← p.find callee
    guard (w == g.result && has (.reg d) w && g.params.length == bs.length)
    let args ← g.params.zipIdx.mapM fun (s,i) => argument p f g bs s i
    return args.flatten ++ [.rel .call (.entry callee),.mark (.resume k),
      modReg 0x85 2 2,whenCC 5 (.leave f.id),save 0 (off (.reg d)),next]
  | .ret r =>
    guard (has (.reg r) f.result)
    return [loadReg 0 r,mov 2 0,jump (.leave f.id)]
  | .trap tag => guard (tag < 15); return raise f.id tag
  | _ => none

def labelled (p : Program) (i : Site × Instruction) : Option Asm := do
  let f ← p.find i.1.definition
  return Part.mark (.site i.1) :: (← row p f i.1 i.2.action)

def lower (p : Program) : Option Asm := do
  let first ← p.find p.entry
  let defs := first :: p.functions.filter (fun f => f.id != p.entry)
  guard (defs.length == p.functions.length)
  let headers ← defs.mapM (entry p)
  let rows ← p.code.mapM (labelled p)
  return headers.flatten ++ rows.flatten ++ defs.flatMap (leave p)

def emit (base : Nat) (p : Program) : Option Text := do
  assemble base (← lower p)

theorem emitted {text : Text} (ok : emit base p = some text) :
    (∃ asm, lower p = some asm ∧ assemble base asm = some text) ∧
    decodeStream base text.listing.bytes = some text.lines ∧
    Stream.Partition base text.listing.bytes text.lines ∧
    text.lines.flatMap (fun l => encode l.inst) = text.listing.bytes ∧
    text.lines.map Line.boundary = text.listing.expected := by
  obtain ⟨asm,code,out⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,read,bounds,part,bytes,_⟩ := assembled out
  exact ⟨⟨asm,code,out⟩,read,part,bytes,bounds⟩

private theorem includes {items : Code} (h : items.mapM (labelled p) = some rows)
    (mem : i ∈ items) : ∃ xs ∈ rows, labelled p i = some xs := by
  induction items generalizing rows with
  | nil => contradiction
  | cons a rest ih =>
    rw [List.mapM_cons] at h
    obtain ⟨xs,head,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,tail,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨xs,List.mem_cons_self,head⟩
    · obtain ⟨body,inTail,eq⟩ := ih tail later
      exact ⟨body,List.mem_cons_of_mem _ inTail,eq⟩

-- This statement covers every row, including untaken arms and calls
-- back to the same entry. It has no execution or argument premises.
theorem row_image (ok : emit base p = some t) (mem : (k,i) ∈ p.code) :
    ∃ f pc body, p.find k.definition = some f ∧ row p f k i.action = some body ∧
      address t.listing.symbols (.site k) = some pc ∧ t.Encodes pc body := by
  obtain ⟨⟨_,code,asm⟩,_⟩ := emitted ok
  obtain ⟨first,_,h⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨headers,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows,all,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,inRows,label⟩ := includes all mem
  obtain ⟨f,fn,h⟩ := Option.bind_eq_some_iff.mp label
  obtain ⟨body,bodyEq,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp inRows
  obtain ⟨_,_,_,_,_,_,read⟩ := assembled asm
  have fits := encodes (t := t) read (fun _ x => x)
  simp only [List.flatten_append,List.flatten_cons,List.append_assoc,List.cons_append] at fits
  rw [← List.append_assoc headers.flatten before.flatten] at fits
  obtain ⟨pc,key,fragment⟩ := fits.slice
  exact ⟨f,pc,body,fn,bodyEq,key,fragment⟩

-- Check supplied bytes against the whole regenerated image. Just
-- partitioning the candidate would allow a branch to another valid site.
def matchesCode (base : Nat) (p : Program) (bytes : Octets) : Bool :=
  (emit base p).any fun text => decide (text.listing.bytes = bytes)

theorem bound (ok : matchesCode base p bytes = true) :
    ∃ text, emit base p = some text ∧ text.listing.bytes = bytes ∧
      Stream.Partition base bytes text.lines := by
  unfold matchesCode at ok
  cases h : emit base p with
  | none => rw [h] at ok; contradiction
  | some text =>
    rw [h] at ok
    have eq : text.listing.bytes = bytes := of_decide_eq_true ok
    exact ⟨_,rfl,eq,eq ▸ (emitted h).2.2.1⟩

end Oath.X64.Structural
