import Oath.X64.Decode
import Oath.X64.ElfDecode

/- The instruction reader has no dependency on the ELF length walk.
   At the image boundary compare every address, length and edge, including
   cold blocks and references to slots outside the entry symbol. -/
namespace Oath.X64
set_option backward.match.sparseCases false

deriving instance DecidableEq for Edge
deriving instance DecidableEq for Boundary

namespace Inst

def direct (i : Inst) (pc : Nat) :=
  displacement (pc+i.length) i.fields.imm (8*i.fields.head.immBytes i.fields.modRM)

def rip (i : Inst) (pc : Nat) := displacement (pc+i.length) i.fields.disp 32

def transfer (i : Inst) := i.operation.name matches .call | .jmp | .jcc _
def calls (i : Inst) := i.operation.name matches .call
def padding (i : Inst) := i.operation.name matches .nop

-- Only RIP-relative indirect transfers have a statically identifiable
-- slot in this profile. A register-indirect instruction can be read on
-- its own, but cannot supply a checked stream edge.
def edge (i : Inst) (pc : Nat) : Option Edge :=
  if i.transfer then
    if i.fields.head.modRM then
      if i.fields.modRM.rip then (i.rip pc).map Edge.indirect else none
    else if i.calls then (i.direct pc).map Edge.call
    else (i.direct pc).map Edge.branch
  else if i.fields.modRM.rip && !i.padding then
    (i.rip pc).map Edge.reference
  else some .other

def Resolved (i : Inst) (pc : Nat) : Edge → Prop
  | .branch dest | .call dest =>
    displacement (pc+i.length) i.fields.imm (8*i.fields.head.immBytes i.fields.modRM) = some dest
  | .reference dest | .indirect dest =>
    i.fields.modRM.rip = true ∧ displacement (pc+i.length) i.fields.disp 32 = some dest
  | .other => True

theorem end_pc {i : Inst} (h : i.edge pc = some e) : i.Resolved pc e := by
  unfold edge at h
  split at h
  · split at h
    · split at h
      · next rip =>
        obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rip,read⟩
      · contradiction
    · split at h <;> obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp h <;> exact read
  · split at h
    · next rip =>
      obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨(Bool.and_eq_true_iff.mp rip).1,read⟩
    · cases h; exact True.intro

end Inst

structure Line where
  pc : Nat
  inst : Inst
  edge : Edge

def Line.boundary (l : Line) : Boundary := ⟨l.pc,l.inst.length,l.edge⟩

namespace Stream

def walk (pc : Nat) (xs : Octets) : Nat → Option (List Line)
  | 0 => if xs.isEmpty then some [] else none
  | fuel+1 => do
    if xs.isEmpty then return []
    let (i,rest) ← readInst xs
    let next := pc+i.length
    guard (next < 2^64)
    let edge ← i.edge pc
    return ⟨pc,i,edge⟩ :: (← walk next rest fuel)

inductive Partition : Nat → Octets → List Line → Prop where
  | nil : Partition pc [] []
  | cons {l : Line} (endOk : l.pc+l.inst.length < 2^64)
      (resolved : l.inst.edge l.pc = some l.edge)
      (tail : Partition (l.pc+l.inst.length) rest ls) :
      Partition l.pc (encode l.inst ++ rest) (l::ls)

theorem walk_sound (h : walk pc xs fuel = some ls) : Partition pc xs ls := by
  induction fuel generalizing pc xs ls with
  | zero =>
    cases xs with
    | nil => cases h; exact .nil
    | cons => contradiction
  | succ n ih =>
    cases xs with
    | nil => cases h; exact .nil
    | cons x xs =>
      rw [walk,ite_eq_right (show ¬ (x::xs).isEmpty = true from Bool.false_ne_true)] at h
      obtain ⟨⟨i,rest⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      simp only [guard] at h
      split at h
      · next small =>
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨edge,found,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨tail,step,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rw [readInst_exact read]
        exact .cons (l := ⟨pc,i,edge⟩) small found (ih step)
      · contradiction

theorem Partition.bytes (h : Partition pc xs ls) :
    ls.flatMap (fun l => encode l.inst) = xs := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => rw [List.flatMap_cons,ih]

theorem Partition.member (h : Partition pc xs ls) (mem : l ∈ ls) :
    pc ≤ l.pc ∧ l.pc+l.inst.length ≤ pc+xs.length ∧
    l.pc+l.inst.length < 2^64 ∧ l.inst.Resolved l.pc l.edge := by
  induction h with
  | nil => contradiction
  | @cons hd rest tail small edge _ ih =>
    rw [List.length_append,← Nat.add_assoc]
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨Nat.le_refl _,Nat.le_add_right ..,small,Inst.end_pc edge⟩
    · obtain ⟨lo,hi,r⟩ := ih later
      exact ⟨Nat.le_trans (Nat.le_add_right ..) lo,hi,r⟩

theorem Partition.disjoint (h : Partition pc xs ls) :
    (ls.map Line.boundary).Pairwise (fun a b => a.addr+a.length ≤ b.addr) := by
  induction h with
  | nil => exact .nil
  | cons _ _ tail ih =>
    refine List.Pairwise.cons ?_ ih
    intro b mem
    obtain ⟨_,hl,rfl⟩ := List.mem_map.mp mem
    exact (tail.member hl).1

def valid (pc size : Nat) (ls : List Line) (l : Line) : Bool :=
  let starts := fun t => ls.any (fun k => k.pc == t)
  match l.edge with
  | .branch t => starts t
  | .call t => !(pc ≤ t && t < pc+size) || starts t
  | _ => true

end Stream

def decodeStream (pc : Nat) (xs : Octets) : Option (List Line) := do
  let ls ← Stream.walk pc xs xs.length
  Option.guard (fun lines => lines.all (Stream.valid pc xs.length lines)) ls

theorem stream_sound (h : decodeStream pc xs = some ls) :
    Stream.Partition pc xs ls ∧ ∀ l ∈ ls, Stream.valid pc xs.length ls l = true := by
  obtain ⟨_,walk,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,all⟩ := Option.guard_eq_some_iff.mp ok
  exact ⟨Stream.walk_sound walk,List.all_eq_true.mp all⟩

theorem stream_target (h : decodeStream pc xs = some ls) (mem : l ∈ ls)
    (localEdge : l.edge = .branch t ∨ (l.edge = .call t ∧ pc ≤ t ∧ t < pc+xs.length)) :
    ∃ k ∈ ls, k.pc = t := by
  have ok := (stream_sound h).2 l mem
  have start : ls.any (fun k => k.pc == t) = true := by
    rcases localEdge with branch | ⟨call,lo,hi⟩
    · simpa only [Stream.valid,branch] using ok
    · simpa only [Stream.valid,call,decide_eq_true lo,decide_eq_true hi,
        Bool.and_true,Bool.not_true,Bool.false_or] using ok
  obtain ⟨k,hk,eq⟩ := List.any_eq_true.mp start
  exact ⟨k,hk,Nat.eq_of_beq_eq_true eq⟩

def agree (pc : Nat) (xs : Octets) (bs : List Boundary) : Option (List Line) := do
  let ls ← decodeStream pc xs
  Option.guard (fun lines => decide (lines.map Line.boundary = bs)) ls

theorem agree_sound (h : agree pc xs bs = some ls) :
    decodeStream pc xs = some ls ∧ ls.map Line.boundary = bs ∧
    bs.Pairwise (fun a b => a.addr+a.length ≤ b.addr) := by
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl,same⟩ := Option.guard_eq_some_iff.mp ok
  obtain rfl := of_decide_eq_true same
  exact ⟨read,rfl,(stream_sound read).1.disjoint⟩

def decodeEntry (a : Bytes) (name : Octets) (bias : Nat := 0) : Option (ElfImage × List Line) := do
  let e ← decodeElf a name bias
  return (e,← agree e.entry.value e.body.toList e.boundaries)

theorem decodeEntry_sound (h : decodeEntry a name bias = some (e,ls)) :
    Decoded a name bias e ∧ Stream.Partition e.entry.value e.body.toList ls ∧
    ls.map Line.boundary = e.boundaries ∧
    e.boundaries.Pairwise (fun x y => x.addr+x.length ≤ y.addr) := by
  obtain ⟨_,file,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,check,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨stream,eq,disjoint⟩ := agree_sound check
  exact ⟨decodeElf_sound file,(stream_sound stream).1,eq,disjoint⟩

end Oath.X64
