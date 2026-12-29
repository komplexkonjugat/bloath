import Oath.X64.SharedBytes
import Lean.Elab.Tactic.Basic

/- Reconstruct the consumer's records from the bytes, independently of
   the writer. Small reflexivity proofs keep the variable payload out of
   reductions of the fixed-size ELF records. -/
namespace Oath.X64.Structural.DSO
set_option backward.match.sparseCases false
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def head : ElfHeader := ⟨64,8,0x480,11,10⟩

def segments : List X64.Segment :=
  [⟨1,4,0,0,0x800,0x800,4096⟩,⟨1,6,0x800,got,0x800,0x800,4096⟩,
   ⟨1,5,0x1000,0x2000,0x4000,0x4000,4096⟩,⟨1,4,0x5000,poolPC,4096,4096,4096⟩,
   ⟨2,6,0x840,0x1840,176,176,8⟩,⟨7,4,0x828,0x1828,24,24,8⟩,
   ⟨0x6474e552,4,0x800,got,0x800,0x800,1⟩,⟨0x6474e551,6,0,0,0,0,16⟩]

def text : Section := ⟨5,ascii ".text",1,6,0x2000,0x1000,0x4000,0,0,16,0⟩
def ro : Section := ⟨6,ascii ".rodata",1,2,poolPC,0x5000,4096,0,0,16,0⟩
def str : Section := ⟨2,ascii ".dynstr",3,2,0x2b0,0x2b0,79,0,0,1,0⟩
def dyn : Section := ⟨9,ascii ".dynamic",6,3,0x1840,0x840,176,2,0,8,16⟩
def records : List Section :=
  [⟨0,[],0,0,0,0,0,0,0,0,0⟩,
   ⟨1,ascii ".dynsym",11,2,0x200,0x200,168,2,1,8,24⟩,str,
   ⟨3,ascii ".gnu.hash",0x6ffffff6,2,0x320,0x320,40,1,0,8,0⟩,
   ⟨4,ascii ".rela.dyn",4,2,0x350,0x350,120,1,0,8,24⟩,text,ro,
   ⟨7,ascii ".got",1,3,got,0x800,40,0,0,8,8⟩,
   ⟨8,ascii ".tdata",1,0x403,0x1828,0x828,24,0,0,8,0⟩,dyn,
   ⟨10,ascii ".shstrtab",3,0,0,0x400,82,0,0,1,0⟩]

def file : Layout := ⟨head,0,segments,records⟩
def tags : List Tag :=
  [(1,69),(6,0x200),(11,24),(5,0x2b0),(10,79),(7,0x350),(8,120),(9,24),
   (0x6ffffef5,0x320),(30,24),(0,0)]

def entry : Symbol := ⟨4,name,1,2,3,5,entryPC,32,none⟩
def last : Symbol := ⟨5,lastName,1,2,3,5,lastPC,15,none⟩
def service (i : Nat) (s : String) : Symbol := ⟨i,ascii s,1,2,0,0,0,0,none⟩
def syms : List Symbol :=
  [⟨0,[],0,0,0,0,0,0,none⟩,service 1 "calloc",service 2 "memcpy",service 3 "free",
   entry,last,⟨6,ascii "__blood_in_trap",1,6,3,8,4,1,none⟩]
def relocs : List Relocation :=
  [⟨got,6,.service (service 1 "calloc"),none⟩,⟨got+8,6,.service (service 2 "memcpy"),none⟩,
   ⟨got+16,6,.service (service 3 "free"),none⟩,⟨got+24,18,.tlsOffset 0,none⟩,
   ⟨got+32,8,.image poolPC,none⟩]

private def segmentFields (s : X64.Segment) :=
  [s.kind,s.flags,s.offset,s.addr,s.filesz,s.memsz,s.align]

private def sectionFields (s : Section) :=
  (s.name,[s.index,s.kind,s.flags,s.addr,s.offset,s.size,s.link,s.info,s.align,s.entsize])

private theorem compareRows {α β : Type} [DecidableEq β] {f : α → β}
    (inj : ∀ a b, f a = f b → a = b) {xs : Option (List α)} {ys : List α}
    (checked : xs.any (fun ls => decide (ls.map f = ys.map f)) = true) : xs = some ys := by
  obtain ⟨ls,eq,hit⟩ := (Option.any_eq_true ..).mp checked
  rw [eq]
  apply congrArg some
  have same := of_decide_eq_true hit
  clear eq hit checked
  induction ls generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons a ls ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨e,tail⟩ := List.cons.inj same
      rw [inj a b e,ih tail]

-- Only supply Eq.refl of the right-hand side. Checking definitional
-- equality in the kernel avoids an extra elaborator normalization.
local macro "record_rfl" : tactic => `(tactic| run_tac
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (← Lean.Meta.mkEqRefl (← g.getType).appArg!))

variable {code pool : Octets}
variable (hc : code.length ≤ bodySize) (hp : pool.length ≤ poolSize)
include hc hp

theorem read_header : ElfHeader.read (serialize code pool) = some head := by
  simp only [ElfHeader.read,ElfHeader.profile,Bytes.u64,Bytes.u32,Bytes.u16,Bytes.word,
    slice_list,capacity hc hp,cursor]
  record_rfl

private theorem segment_values : (table (serialize code pool) head.phoff head.phnum 56
    (X64.Segment.read (serialize code pool))).any
    (fun xs => decide (xs.map segmentFields = segments.map segmentFields)) = true := by
  simp only [table,X64.Segment.read,Bytes.u64,Bytes.u32,Bytes.word,slice_list,capacity hc hp,cursor]
  record_rfl

theorem read_segments : table (serialize code pool) head.phoff head.phnum 56
    (X64.Segment.read (serialize code pool)) = some segments := by
  refine compareRows ?_ (segment_values hc hp)
  rintro ⟨⟩ ⟨⟩ h
  simpa only [segmentFields,List.cons.injEq,eq_self,and_true,X64.Segment.mk.injEq] using h

private theorem section_values : (head.sections (serialize code pool)).any
    (fun xs => decide (xs.map sectionFields = records.map sectionFields)) = true := by
  simp only [ElfHeader.sections,table,Section.read,Section.stringTable,Section.stringAt,
    Bytes.cstring,scanning,Bytes.u64,Bytes.u32,Bytes.u8,Bytes.word,slice_list,capacity hc hp,cursor]
  record_rfl

theorem read_sections : head.sections (serialize code pool) = some records := by
  refine compareRows ?_ (section_values hc hp)
  rintro ⟨⟩ ⟨⟩ h
  simp only [sectionFields,Prod.mk.injEq,List.cons.injEq,eq_self,and_true] at h
  rw [Section.mk.injEq]
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem read_layout : Layout.read (serialize code pool) 0 = some file := by
  unfold Layout.read
  refine Option.bind_eq_some_iff.mpr ⟨_,read_header hc hp,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,read_segments hc hp,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,read_sections hc hp,?_⟩
  simp only [Section.stringTable,Bytes.u8,Bytes.word,slice_list,capacity hc hp,cursor]
  record_rfl

private theorem tag_values : (file.dynamic (serialize code pool) str dyn).any
    (fun xs => decide (xs = tags)) = true := by
  simp only [Layout.dynamic,Section.rows,table,Section.stringAt,Bytes.cstring,scanning,
    Bytes.u64,Bytes.word,slice_list,capacity hc hp,cursor]
  record_rfl

theorem read_tags : file.dynamic (serialize code pool) str dyn = some tags := by
  obtain ⟨_,eq,hit⟩ := (Option.any_eq_true ..).mp (tag_values hc hp)
  rw [eq,of_decide_eq_true hit]

theorem read_symbols : file.symbols (serialize code pool) tags text str = some syms := by
  simp only [Layout.symbols,checkHash,Section.rows,table,Symbol.read,Section.stringAt,Bytes.cstring,
    scanning,Bytes.u64,Bytes.u32,Bytes.u16,Bytes.u8,Bytes.word,slice_list,capacity hc hp,cursor]
  record_rfl

theorem read_rela : file.rela (serialize code pool) syms false = some relocs := by
  let a := serialize code pool
  let s : Section := ⟨4,ascii ".rela.dyn",4,2,0x350,0x350,120,1,0,8,24⟩
  change (s.rows a 24 fun i pos => do
    let info ← a.u64 (pos+8)
    file.resolve a syms false i (← a.u64 pos) (info%2^32) (info/2^32) (← a.u64 (pos+16))) = _
  simp only [a,Section.rows,table,Bytes.u64,Bytes.word,slice_list,capacity hc hp,cursor]
  record_rfl

theorem read_relocations : file.relocations (serialize code pool) tags syms = some relocs := by
  unfold Layout.relocations
  exact Option.bind_eq_some_iff.mpr ⟨_,read_rela hc hp,rfl⟩

end Oath.X64.Structural.DSO
