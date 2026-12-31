import Oath.X64.StorageEmit

/- The caller supplies mathematical arguments, a mapping and the incoming
   register file. A descriptor must denote those exact words in that
   mapping. Immutable arguments can alias one another. -/
namespace Oath.X64.Structural.Storage
open Oath.BIR.Opt.Release (Platform Arg Param lowWord)
open Oath.BIR.Generic (Config Datum sliceWord)
set_option backward.match.sparseCases false

structure Host where
  tls : TrapSlots
  start : Machine
  args : List Arg

def channel (m : Machine) (i : Nat) : Option Nat := do
  match BIR.Generic.V31.nth SysV.integers i with
  | some r => m.core.regs.read r
  | none => m.core.mem.load ((← m.core.regs.read GP.rsp)+8+8*(i-6)) 8

def raw : Arg → List Nat
  | .word v => [v]
  | .view a xs => [a,xs.length]

def descriptorOK (ptr n : Nat) (size : Option Nat) (base count : Nat) :=
  Platform.linux.extent ptr n && size.all (· == n) && ptr == base && n == count

theorem full_length (ok : descriptorOK ptr n size base count = true) :
    ptr = base ∧ n = count ∧ (n = 0 ∨ ptr ≠ 0) ∧ n < 2^48 ∧ ptr+4*n < 2^64 ∧
      lowWord n = count % 2^32 := by
  obtain ⟨pair,eq⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,addr⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨nonzero,limit,stop⟩ := BIR.Opt.Release.linux_extent (Bool.and_eq_true_iff.mp valid).1
  have sizeEq := Nat.eq_of_beq_eq_true eq
  exact ⟨Nat.eq_of_beq_eq_true addr,sizeEq,nonzero,limit,stop,congrArg lowWord sizeEq⟩

def inputs (m : Machine) : Nat → Inputs → List Arg → Bool
  | _,[],[] => true
  | i,(_, .word w)::ps,.word x::xs =>
    (channel m i).any (fun v => v%2^w == x) && inputs m (i+1) ps xs
  | i,(_, .view size)::ps,.view a data::xs =>
    (channel m i).any (fun ptr => (channel m (i+1)).any fun n =>
      descriptorOK ptr n size a data.length) && inputs m (i+2) ps xs
  | _,_,_ => false

theorem input_view (ok : inputs m i ((s,.view size)::ps) (.view a data::xs) = true) :
    channel m i = some a ∧ channel m (i+1) = some data.length ∧
    Platform.linux.extent a data.length = true ∧ inputs m (i+2) ps xs = true := by
  obtain ⟨arg,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ptr,base,h⟩ := (Option.any_eq_true _ _).mp arg
  obtain ⟨n,count,h⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨rfl,rfl,_⟩ := full_length h
  exact ⟨base,count,(Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1,rest⟩

def backing (m : ByteMap) (base : Nat) (xs : List Nat) :=
  (List.range xs.length).all fun i => decide (m.load (base+i*4) 4 = some (sliceWord xs i))

def immutable (m : ByteMap) (args : List Arg) := args.all fun
  | .word _ => true
  | .view a xs => backing m a xs

theorem read_view (ok : immutable m args = true) (mem : Arg.view a xs ∈ args) (lt : i < xs.length) :
    m.load (a+i*4) 4 = some (sliceWord xs i) := by
  have valid : backing m a xs = true := List.all_eq_true.mp ok _ mem
  exact of_decide_eq_true (List.all_eq_true.mp valid _ (List.mem_range.mpr lt))

def codeArea (e : Image) : Area := ⟨e.base,e.code.listing.bytes.length⟩

def regions (stack tls code : Area) (args : List Arg) :=
  stack.separate tls && stack.separate code && tls.separate code && args.all fun
    | .word _ => true
    | .view a xs =>
      let s : Slice := ⟨a,xs.length,4⟩
      s.domain stack tls && s.bytes.separate code

theorem separated (ok : regions stack tls code args = true) :
    (∀ p, stack.Has p → ¬ tls.Has p ∧ ¬ code.Has p) ∧
    (∀ p, tls.Has p → ¬ code.Has p) ∧
    ∀ a xs, Arg.view a xs ∈ args → ∀ i, i < xs.length → ∀ k, k < 4 →
      let p := a+i*4+k
      p < 2^64 ∧ ¬ stack.Has p ∧ ¬ tls.Has p ∧ ¬ code.Has p := by
  obtain ⟨common,views⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pair,tc⟩ := Bool.and_eq_true_iff.mp common
  obtain ⟨st,sc⟩ := Bool.and_eq_true_iff.mp pair
  refine ⟨fun _ h => ⟨Area.excluded st h,Area.excluded sc h⟩,fun _ h => Area.excluded tc h,?_⟩
  intro a xs mem i ix k byte
  let s : Slice := ⟨a,xs.length,4⟩
  have good : (s.domain stack tls && s.bytes.separate code) = true :=
    List.all_eq_true.mp views _ mem
  obtain ⟨dom,apart⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨bound,hit,lo,hi⟩ := Slice.element dom ix byte
  exact ⟨bound,lo,hi,Area.excluded apart hit⟩

def footprint (e : Image) (a : Activation) := (a.fn.frame e.program).stack a.alloc

def isolated (e : Image) (args : List Arg) (a : Activation) :=
  regions (footprint e a) e.tls.block (codeArea e) args

-- Link a checked activation to the stack allocation. This
-- includes the unprobed remainder, every descending page and the saved
-- return slot. The frame uses no nonvolatile registers for scratch.
theorem probed (ok : openFrame e m fn = some a) :
    let n := (a.fn.frame e.program).locals
    ∃ sp, m.core.regs.read GP.rsp = some sp ∧ a.alloc.bottom+n = sp ∧
      a.alloc.bottom%16 = 0 ∧ Probe.Writable m.core.mem sp n ∧
      ∀ i, i < n/Probe.page →
        a.alloc.bottom ≤ sp-Probe.page*(i+1) ∧
        sp-Probe.page*(i+1)+Probe.page = sp-Probe.page*i ∧
        ∀ k, k < 8 → ∃ c, a.alloc.mem.cell (sp-Probe.page*(i+1)+k) = some c ∧
          c.byte = 0 ∧ c.w = true ∧ c.x = false := by
  obtain ⟨_,_,alloc,align,_⟩ := opened ok
  obtain ⟨sp,mem,rsp,_,_,push,probe,_⟩ := Frame.prologue_sound alloc
  change some m.core.mem = some mem at push
  cases push
  change Probe.allocate m.core.mem sp (a.fn.frame e.program).locals = some a.alloc at probe
  obtain ⟨_,le,eq,top,can,steps⟩ := Probe.sound probe
  refine ⟨sp,rsp,top,align,can,?_⟩
  intro i lt
  obtain ⟨lo,down⟩ := Probe.descending le lt
  exact ⟨eq.symm ▸ lo,down,fun _ byte => Probe.touched steps lt byte⟩

theorem probe_view (ok : openFrame e m fn = some a) (iso : isolated e args a = true)
    (mem : Arg.view addr xs ∈ args) (ix : i < xs.length) (byte : k < 4) :
    a.alloc.mem.cell (addr+i*4+k) = m.core.mem.cell (addr+i*4+k) :=
  Frame.frame_unchanged (opened ok).2.2.1 ((separated iso).2.2 _ _ mem _ ix _ byte).2.1

def prepare (base : Nat) (p : Plan) (t : Text) (h : Host) : Option Image := do
  guard (p.exportFn.valid .linux h.args && inputs h.start 0 p.exportFn.params h.args &&
    immutable h.start.core.mem h.args)
  let sp ← h.start.core.regs.read GP.rsp
  let stop ← h.start.core.mem.load sp 8
  let e : Image := ⟨p.program,base,t,h.tls,h.start,stop⟩
  let bs := t.listing.bytes
  let incoming : Area := ⟨sp,8+8*((h.args.flatMap raw).length-6)⟩
  guard (h.start.core.pc = base ∧ (stop < base ∨ base+bs.length ≤ stop) ∧
    h.start.core.mem.window base bs.length = bs ∧ e.label base = some (.entry p.program.entry) ∧
    regions incoming h.tls.block (codeArea e) h.args = true)
  let a ← openFrame e h.start p.program.entry
  guard (isolated e h.args a)
  return e

theorem prepared (ok : prepare base p t h = some e) :
    e.program = p.program ∧ e.code = t ∧ e.start = h.start ∧ e.tls = h.tls ∧ e.base = base ∧
    h.start.core.pc = base ∧ h.start.core.mem.Executable base t.listing.bytes ∧
    p.exportFn.valid .linux h.args = true ∧ inputs h.start 0 p.exportFn.params h.args = true ∧
    immutable h.start.core.mem h.args = true ∧
    ∃ a, openFrame e h.start p.program.entry = some a ∧ isolated e h.args a = true := by
  simp only [prepare,guard] at ok
  split at ok
  · next valid =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next entry =>
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨a,alloc,ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · next iso =>
        cases ok
        obtain ⟨pair,live⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨args,regs⟩ := Bool.and_eq_true_iff.mp pair
        exact ⟨rfl,rfl,rfl,rfl,rfl,entry.1,
          ByteMap.window_exec (entry.2.2.1.trans (List.append_nil _).symm),
          args,regs,live,a,alloc,iso⟩
      · contradiction
    · contradiction
  · contradiction

end Oath.X64.Structural.Storage
