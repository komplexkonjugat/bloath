import Oath.X64.Stack

/- System V AMD64 register classes and near-call frames. These are
   obligations on the observable parts of a Machine. The body may
   destroy volatile registers, status flags and its own local storage. -/
namespace Oath.X64
set_option backward.match.sparseCases false

namespace SysV

def integers : List GP := [GP.rdi,GP.rsi,GP.rdx,GP.rcx,GP.r8,GP.r9]
def vectors : List GP := [0,1,2,3,4,5,6,7]

def integerArgs (s : Machine) := integers.mapM fun i => s.core.regs.read i
def vectorArgs (s : Machine) := vectors.map fun i => (s.vec i).low

def descriptor (s : Machine) (slot stride : Nat) : Option Slice := do
  let base ← s.core.regs.read (← (integers.drop slot).head?)
  let count ← s.core.regs.read (← (integers.drop (slot+1)).head?)
  return ⟨base,count,stride⟩

def contains (xs : List GP) (i : GP) := xs.any fun j => decide (i = j)

theorem member : contains xs i = true ↔ i ∈ xs := by
  rw [contains,List.any_eq_true]
  exact ⟨fun ⟨j,h,e⟩ => (of_decide_eq_true e).symm ▸ h,fun h => ⟨_,h,decide_eq_true rfl⟩⟩

inductive Result where
  | rax | rdx | xmm0

def Result.read (s : Machine) (w : Nat) : Result → Option Nat
  | .rax => if [8,16,32,64].contains w then s.core.regs.read GP.rax w else none
  | .rdx => if [8,16,32,64].contains w then s.core.regs.read GP.rdx w else none
  | .xmm0 => if [32,64,128].contains w then some ((s.vec 0).low.val%2^w) else none

def beforeCall (sp : Nat) := 8 ≤ sp && sp < 2^64 && sp%16 == 0
def aligned (sp : Nat) := sp+8 < 2^64 && sp%16 == 8

theorem call_alignment (ok : beforeCall sp = true) :
    aligned (sp-8) = true ∧ sp-8+8 = sp := by
  simp only [beforeCall,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at ok
  have eq := Nat.sub_add_cancel ok.1.1
  have plus : sp-8+16 = sp+8 := by rw [← Nat.add_assoc (sp-8) 8 8,eq]
  refine ⟨?_,eq⟩
  rw [aligned,eq,← Nat.add_mod_right (sp-8) 16,plus,Nat.add_mod,ok.2,decide_eq_true ok.1.2]
  rfl

theorem return_alignment (ok : aligned sp = true) : beforeCall (sp+8) = true := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at ok
  rw [beforeCall,Nat.add_mod,ok.2,decide_eq_true ok.1,decide_eq_true (Nat.le_add_left 8 sp)]
  rfl

def ready (s : Machine) (sp : Nat) :=
  aligned sp && MXCSR.valid s.mxcsr && s.core.regs.preserved s.core.regs &&
    (s.core.mem.load sp 8).isSome

-- Only bits 0..5 of MXCSR are caller-saved. The resume PC comes
-- from the entry's readable return slot, never from an exit witness.
def returned (s out : Machine) : Bool :=
  match s.core.regs.read GP.rsp with
  | none => false
  | some sp => ready s sp && out.mxcsr/64 == s.mxcsr/64 &&
    (s.core.mem.load sp 8).any (fun pc => s.core.returned out.core pc)

theorem frame_return {s out : Machine} (h : returned s out = true) :
    ∃ sp pc, s.core.regs.read GP.rsp = some sp ∧ aligned sp = true ∧
      s.core.mem.load sp 8 = some pc ∧ out.core.pc = pc ∧
      out.core.regs.read GP.rsp = some (sp+8) ∧ beforeCall (sp+8) = true ∧
      out.mxcsr/64 = s.mxcsr/64 ∧ s.core.regs.preserved out.core.regs = true := by
  unfold returned at h
  split at h
  · contradiction
  · next sp start =>
    obtain ⟨pair,exit⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨entry,ctrl⟩ := Bool.and_eq_true_iff.mp pair
    unfold ready at entry
    simp only [Bool.and_eq_true] at entry
    have align := entry.1.1.1
    obtain ⟨pc,read⟩ := Option.isSome_iff_exists.mp entry.2
    rw [read] at exit
    change s.core.returned out.core pc = true at exit
    rw [State.returned,start] at exit
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp exit
    obtain ⟨saved,resume⟩ := Bool.and_eq_true_iff.mp left
    refine ⟨sp,pc,start,align,read,Nat.eq_of_beq_eq_true resume,?_,
      return_alignment align,Nat.eq_of_beq_eq_true ctrl,saved⟩
    cases post : out.core.regs.read GP.rsp with
    | none => rw [post] at right; contradiction
    | some top => rw [post] at right; exact congrArg some (Nat.eq_of_beq_eq_true right)

theorem callee_saved (h : returned s out = true) (saved : i ∈ Regs.saved) :
    ∃ v, s.core.regs.value i = some v ∧ out.core.regs.value i = some v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,regs⟩ := frame_return h
  exact Regs.callee_saved regs saved

theorem read_sp (r : Regs) (fit : sp < 2^64) :
    (r.write GP.rsp 64 sp).read GP.rsp = some sp := by
  rw [Regs.read,Regs.write64]
  change some (sp%2^64/1%2^64) = _
  rw [Nat.div_one,Nat.mod_mod,Nat.mod_eq_of_lt fit]

end SysV

namespace ByteMap

theorem load_above {a b : ByteMap} (same : ∀ p, cut ≤ p → b.cell p = a.cell p)
    (lo : cut ≤ addr) : b.load addr n = a.load addr n := by
  have eq (k : Nat) := same (addr+k) (Nat.le_trans lo (Nat.le_add_right ..))
  have covered : b.covers Cell.r addr n = a.covers Cell.r addr n := by
    unfold covers
    rw [List.all_congr (l₁ := List.range n) (l₂ := List.range n) (p := fun k =>
      (b.cell (addr+k)).any Cell.r) (q := fun k => (a.cell (addr+k)).any Cell.r)
      rfl (fun k => by rw [eq])]
  have bytes (p k : Nat) (hp : cut ≤ p) : b.gather p k = a.gather p k := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih => rw [gather,gather,same p hp,ih (p+1) (Nat.le.step hp)]
  rw [load,load,covered,bytes addr n lo]

end ByteMap

structure Frame where
  saves : List GP
  locals : Nat

namespace Frame

def slots (xs : List GP) := 8*xs.length

-- Push in prologue order. Check that the just-written word is readable
-- as well: a write-only mapping cannot support the matching pop.
def push (r : Regs) (m : ByteMap) (sp : Nat) : List GP → Option ByteMap
  | [] => some m
  | i::xs => do
    guard (8 ≤ sp)
    let v ← r.value i
    let m' ← m.store (sp-8) 8 v.toNat
    guard (m'.load (sp-8) 8 = some v.toNat)
    push r m' (sp-8) xs

-- Recursing first pops the last word pushed first. All source words
-- come from live memory at exit, including those for RBP and RBX.
def pop (m : ByteMap) (r : Regs) (sp : Nat) : List GP → Option Regs
  | [] => some r
  | i::xs => do
    let rest ← pop m r (sp-8) xs
    let v ← m.load (sp-8) 8
    return rest.write i 64 v

private theorem split_push (h : push r m sp (i::xs) = some out) :
    8 ≤ sp ∧ ∃ v mid, r.value i = some v ∧ m.store (sp-8) 8 v.toNat = some mid ∧
      mid.load (sp-8) 8 = some v.toNat ∧ push r mid (sp-8) xs = some out := by
  simp only [push,guard] at h
  split at h
  · next le =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mid,hm,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next ok => exact ⟨le,v,mid,hv,hm,ok,h⟩
    · contradiction
  · contradiction

theorem push_above (h : push r m sp xs = some out) (lo : sp ≤ p) : out.cell p = m.cell p := by
  induction xs generalizing m sp with
  | nil => cases h; rfl
  | cons i xs ih =>
    obtain ⟨le,_,_,_,stored,_,tail⟩ := split_push h
    rw [ih tail (Nat.le_trans (Nat.sub_le ..) lo)]
    exact ByteMap.store_frame stored fun bad =>
      Nat.not_lt_of_le lo (by rw [Nat.sub_add_cancel le] at bad; exact bad.2)

theorem push_below (h : push r m sp xs = some out) (lt : p < sp-slots xs) :
    out.cell p = m.cell p := by
  induction xs generalizing m sp with
  | nil => cases h; rfl
  | cons i xs ih =>
    obtain ⟨_,_,_,_,stored,_,tail⟩ := split_push h
    rw [slots,List.length_cons,Nat.mul_succ,Nat.add_comm,← Nat.sub_sub] at lt
    rw [ih tail lt]
    exact ByteMap.store_frame stored fun bad =>
      Nat.not_lt_of_le (Nat.le_trans (Nat.sub_le ..) bad.1) lt

theorem restore (h : push r m sp xs = some out) (body : Regs) {last : ByteMap}
    (intact : ∀ a, sp-slots xs ≤ a → a < sp → last.load a 8 = out.load a 8) :
    ∃ regs, pop last body sp xs = some regs ∧ ∀ j,
      regs.value j = if SysV.contains xs j then r.value j else body.value j := by
  induction xs generalizing m sp with
  | nil => exact ⟨body,rfl,fun _ => rfl⟩
  | cons i xs ih =>
    obtain ⟨le,v,mid,val,_,read,tail⟩ := split_push h
    have endEq : sp-slots (i::xs) = sp-8-slots xs := by
      rw [slots,List.length_cons,Nat.mul_succ,Nat.add_comm,← Nat.sub_sub]; rfl
    rw [endEq] at intact
    have lt := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) le) (by decide : 0 < 8)
    obtain ⟨rest,popped,values⟩ := ih tail fun a low high => intact a low (Nat.lt_trans high lt)
    have hit := (intact _ (Nat.sub_le ..) lt).trans
      ((ByteMap.load_above (fun _ => push_above tail) (Nat.le_refl _)).trans read)
    refine ⟨rest.write i 64 v.toNat,?_,?_⟩
    · exact Option.bind_eq_some_iff.mpr ⟨rest,popped,Option.bind_eq_some_iff.mpr ⟨_,hit,rfl⟩⟩
    · intro j
      by_cases eq : i = j
      · subst j
        rw [Regs.write64,ite_eq_left (SysV.member.mpr List.mem_cons_self),val]
        exact congrArg some UInt64.ofNat_toNat
      · rw [Regs.write_other _ eq,values]
        rw [SysV.contains,SysV.contains,List.any_cons,decide_eq_false (Ne.symm eq),Bool.false_or]

def prologue (f : Frame) (s : Machine) : Option Probe.Allocation := do
  let sp ← s.core.regs.read GP.rsp
  guard (SysV.ready s sp && slots f.saves ≤ sp && f.saves.all (SysV.contains Regs.saved))
  let m ← push s.core.regs s.core.mem sp f.saves
  Probe.allocate m (sp-slots f.saves) f.locals

def epilogue (f : Frame) (body : Machine) : Option Machine := do
  let bottom ← body.core.regs.read GP.rsp
  let sp := bottom+f.locals+slots f.saves
  guard (sp+8 < 2^64)
  let regs ← pop body.core.mem body.core.regs sp f.saves
  let pc ← body.core.mem.load sp 8
  return {body with core := {body.core with regs := regs.write GP.rsp 64 (sp+8),pc}}

theorem prologue_sound {f : Frame} {s : Machine} (ok : f.prologue s = some a) :
    ∃ sp m, s.core.regs.read GP.rsp = some sp ∧ SysV.ready s sp = true ∧
      slots f.saves ≤ sp ∧ push s.core.regs s.core.mem sp f.saves = some m ∧
      Probe.allocate m (sp-slots f.saves) f.locals = some a ∧
      a.bottom+f.locals+slots f.saves = sp := by
  obtain ⟨sp,start,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at h
  split at h
  · next good =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,save,alloc⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨entry,room⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1
    have le := of_decide_eq_true room
    exact ⟨sp,m,start,entry,le,save,alloc,by rw [(Probe.sound alloc).2.2.2.1,Nat.sub_add_cancel le]⟩
  · contradiction

theorem locals_writable {f : Frame} {s : Machine} (ok : f.prologue s = some a) :
    Probe.Writable s.core.mem (a.bottom+f.locals) f.locals := by
  obtain ⟨_,_,_,_,_,save,alloc,_⟩ := prologue_sound ok
  obtain ⟨_,_,_,eq,can,_⟩ := Probe.sound alloc
  rw [eq]
  intro p lo hi
  rw [← push_below save hi]
  exact can p lo hi

-- The full stack footprint includes spills as well as local storage.
def stack (f : Frame) (a : Probe.Allocation) : Area :=
  ⟨a.bottom,f.locals+slots f.saves+8⟩

theorem frame_unchanged {f : Frame} {s : Machine} (ok : f.prologue s = some a)
    (away : ¬ (f.stack a).Has p) : a.mem.cell p = s.core.mem.cell p := by
  obtain ⟨sp,m,_,_,_,save,alloc,endEq⟩ := prologue_sound ok
  obtain ⟨_,_,bottom,_,_,_⟩ := Probe.sound alloc
  rcases Nat.lt_or_ge p a.bottom with lo|hi
  · rw [bottom] at lo
    rw [Probe.unchanged alloc (fun bad => Nat.not_lt_of_le bad.1 lo)]
    exact push_below save (Nat.lt_of_lt_of_le lo (Nat.sub_le ..))
  · have ge : sp+8 ≤ p := Nat.le_of_not_gt fun lt =>
      away ⟨hi,by rw [stack]; dsimp only; rw [← Nat.add_assoc,← Nat.add_assoc,endEq]; exact lt⟩
    have above := Nat.le_trans (Nat.le_add_right ..) ge
    rw [Probe.caller alloc (Nat.le_trans (Nat.sub_le ..) above),push_above save above]

theorem slice_unchanged {f : Frame} {s : Machine} {d : Slice} (ok : f.prologue s = some a)
    (domain : d.domain (f.stack a) tls = true) (atP : d.bytes.Has p) :
    a.mem.cell p = s.core.mem.cell p := frame_unchanged ok (Slice.non_overlap domain atP).1

-- The body must give back its allocated stack pointer and leave
-- the spill slots and return address intact. It may change any saved
-- register that has a corresponding slot.
structure Compliant (f : Frame) (s : Machine) (a : Probe.Allocation) (body : Machine) : Prop where
  stack : body.core.regs.read GP.rsp = some a.bottom
  control : body.mxcsr/64 = s.mxcsr/64
  slotsIntact : ∀ p, a.bottom+f.locals ≤ p → p ≤ a.bottom+f.locals+slots f.saves →
    body.core.mem.load p 8 = a.mem.load p 8
  unspilled : ∀ i ∈ Regs.saved, i ∉ f.saves → body.core.regs.value i = s.core.regs.value i

theorem preservation {f : Frame} {s body : Machine} (ok : f.prologue s = some a)
    (work : f.Compliant s a body) :
    ∃ out, f.epilogue body = some out ∧ SysV.returned s out = true := by
  obtain ⟨sp,m,start,ready,le,save,alloc,endEq⟩ := prologue_sound ok
  have entry := ready
  simp only [SysV.ready,SysV.aligned,Bool.and_eq_true,decide_eq_true_eq] at entry
  have fit := entry.1.1.1.1
  obtain ⟨pc,read⟩ := Option.isSome_iff_exists.mp entry.2
  have same := work.slotsIntact
  rw [endEq,(Probe.sound alloc).2.2.2.1] at same
  have intact (p : Nat) (lo : sp-slots f.saves ≤ p) (hi : p ≤ sp) :
      body.core.mem.load p 8 = m.load p 8 :=
    (same p lo hi).trans (ByteMap.load_above (fun _ => Probe.caller alloc) lo)
  have resume := (intact sp (Nat.sub_le ..) (Nat.le_refl _)).trans
    ((ByteMap.load_above (fun _ => push_above save) (Nat.le_refl _)).trans read)
  obtain ⟨r,popped,values⟩ := restore save body.core.regs
    (fun p low high => intact p low (Nat.le_of_lt high))
  let regs := r.write GP.rsp 64 (sp+8)
  have saved : s.core.regs.preserved regs = true := by
    apply List.all_eq_true.mpr
    intro i mem
    have ne : GP.rsp ≠ i := fun eq => Bool.false_ne_true
      (SysV.member.mpr (eq.symm ▸ mem : GP.rsp ∈ Regs.saved))
    obtain ⟨_,defd,_⟩ := Regs.callee_saved entry.1.2 mem
    have eq : regs.value i = s.core.regs.value i := by
      rw [Regs.write_other _ ne,values]
      split
      · rfl
      · next no => exact work.unspilled i mem (fun h => no (SysV.member.mpr h))
    rw [eq,defd]; exact Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true rfl⟩
  let out : Machine := {body with core := {body.core with regs,pc}}
  refine ⟨out,?_,?_⟩
  · unfold epilogue
    rw [work.stack]
    refine Option.bind_eq_some_iff.mpr ⟨a.bottom,rfl,?_⟩
    dsimp only
    rw [endEq]
    exact Option.bind_eq_some_iff.mpr ⟨(),ite_eq_left fit,Option.bind_eq_some_iff.mpr
      ⟨r,popped,Option.bind_eq_some_iff.mpr ⟨pc,resume,rfl⟩⟩⟩
  · have post : regs.read GP.rsp = some (sp+8) := SysV.read_sp _ fit
    simp only [SysV.returned,start,ready,out,work.control,read,Option.any,State.returned,
      saved,post,Bool.and_eq_true,Nat.beq_eq_true_eq]
    repeat constructor

end Frame
end Oath.X64
