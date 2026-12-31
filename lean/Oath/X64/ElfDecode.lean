import Oath.X64.ElfBranches

/- The consumer supplies the complete shared object and the exact name
   of the entry it expects. All coordinates in the result are link-time
   VAs; the layout checks that the specified load bias can be added. -/
namespace Oath.X64
set_option backward.match.sparseCases false

structure ElfImage where
  layout : Layout
  text : Section
  dynamic : List Tag
  symbols : List Symbol
  relocations : List Relocation
  executable : List Span
  constants : List Span
  entry : Symbol
  body : Bytes
  boundaries : List Boundary

def ElfImage.exports (e : ElfImage) := e.symbols.filter Symbol.exported

def ElfImage.branchTargets (e : ElfImage) : List Nat :=
  e.boundaries.filterMap fun b =>
    match b.edge with
    | .branch dest => some dest
    | _ => none

def selectExport (syms : List Symbol) (requested : Octets) : Option Symbol :=
  match syms.filter (fun y => decide (y.name = requested)) with
  | [y] => Option.guard Symbol.exported y
  | _ => none

theorem selectExport_sound (h : selectExport syms requested = some entry) :
    entry ∈ syms.filter Symbol.exported ∧ entry.name = requested ∧
    ∀ y ∈ syms, y.name = requested → y = entry := by
  unfold selectExport at h
  split at h
  next y found =>
    obtain ⟨rfl,exp⟩ := Option.guard_eq_some_iff.mp h
    have mem := List.mem_filter.mp (found ▸ List.mem_singleton_self y :
      y ∈ syms.filter (fun s => decide (s.name = requested)))
    refine ⟨List.mem_filter.mpr ⟨mem.1,exp⟩,of_decide_eq_true mem.2,?_⟩
    intro z hz name
    have m : z ∈ syms.filter (fun s => decide (s.name = requested)) :=
      List.mem_filter.mpr ⟨hz,decide_eq_true name⟩
    rw [found] at m
    exact List.mem_singleton.mp m
  next => contradiction

def decodeElf (a : Bytes) (requested : Octets) (bias : Nat := 0) : Option ElfImage := do
  let l ← Layout.read a bias
  let text ← l.named ".text"
  let str ← l.named ".dynstr"
  let dyn ← l.named ".dynamic"
  let ds ← l.dynamic a str dyn
  let syms ← l.symbols a ds text str
  let rs ← l.relocations a ds syms
  let entry ← selectExport syms requested
  let off ← l.fileOffset entry.value entry.size
  let body ← a.slice off entry.size
  let bs ← Boundary.walk body entry.value 0 [] body.size
  let code ← l.spans a true
  let data ← l.spans a false
  Option.guard (fun e => e.exports.all (Symbol.inText e.text) &&
    e.boundaries.all (Boundary.valid l text entry rs bs))
    ⟨l,text,ds,syms,rs,code,data,entry,body,bs⟩

/-- In particular, proof clients obtain the checks on the same input,
    symbol table, byte ranges and relocation stream. There is no separate
    caller-provided inventory of bytes, imports or branch destinations. -/
structure Decoded (a : Bytes) (requested : Octets) (bias : Nat) (e : ElfImage) : Prop where
  file : Layout.read a bias = some e.layout
  text : e.layout.named ".text" = some e.text
  symbols : ∃ str dyn, e.layout.named ".dynstr" = some str ∧ e.layout.named ".dynamic" = some dyn ∧
    e.layout.dynamic a str dyn = some e.dynamic ∧
    e.layout.symbols a e.dynamic e.text str = some e.symbols
  relocations : e.layout.relocations a e.dynamic e.symbols = some e.relocations
  executable : e.layout.spans a true = some e.executable
  constants : e.layout.spans a false = some e.constants
  entry : selectExport e.symbols requested = some e.entry
  exports : ∀ y ∈ e.exports, y.inText e.text = true
  body : ∃ off, e.layout.fileOffset e.entry.value e.entry.size = some off ∧
    a.slice off e.entry.size = some e.body
  walk : Boundary.walk e.body e.entry.value 0 [] e.body.size = some e.boundaries
  boundaries : ∀ b ∈ e.boundaries, b.valid e.layout e.text e.entry e.relocations e.boundaries = true

theorem decodeElf_sound (h : decodeElf a requested bias = some e) : Decoded a requested bias e := by
  simp only [decodeElf,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff] at h
  obtain ⟨_,file,_,text,str,hs,dyn,hd,_,ds,_,syms,_,rs,_,entry,off,atOff,_,body,
    _,walk,_,code,_,data,rfl,ok⟩ := h
  rw [Bool.and_eq_true] at ok
  exact ⟨file,text,⟨str,dyn,hs,hd,ds,syms⟩,rs,code,data,entry,List.all_eq_true.mp ok.1,
    ⟨off,atOff,body⟩,walk,List.all_eq_true.mp ok.2⟩

theorem Decoded.entry_bound (h : Decoded a requested bias e) :
    e.entry.name = requested ∧ e.entry ∈ e.exports ∧
    (∀ y ∈ e.symbols, y.name = requested → y = e.entry) ∧
    e.entry.shndx = e.text.index ∧ e.entry.size > 0 ∧ e.text.addr ≤ e.entry.value ∧
    e.entry.value+e.entry.size ≤ e.text.addr+e.text.size ∧
    ∃ off, off+e.entry.size ≤ a.size ∧ e.body.size = e.entry.size ∧
      e.body = a.extract off (off+e.entry.size) ∧ e.layout.fileOffset e.entry.value e.entry.size = some off := by
  obtain ⟨mem,name,unique⟩ := selectExport_sound h.entry
  have ok := h.exports e.entry mem
  simp only [Symbol.inText,Section.covers,inside,fits,Bool.and_eq_true,
    Nat.beq_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨off,atOff,read⟩ := h.body
  obtain ⟨le,_,len,bytes,_⟩ := Bytes.slice_sound read
  exact ⟨name,mem,unique,ok.1.1.2,ok.1.2,ok.2.1,ok.2.2.1,off,le,len,bytes,atOff⟩

theorem Decoded.branch_bound (h : Decoded a requested bias e) (mem : dest ∈ e.branchTargets) :
    ∃ b ∈ e.boundaries, b.addr = dest ∧ e.entry.value ≤ dest ∧ dest < e.entry.value+e.entry.size := by
  obtain ⟨b,hb,edge⟩ := List.mem_filterMap.mp mem
  cases he : b.edge <;> rw [he] at edge <;> try contradiction
  cases edge
  obtain ⟨t,ht,eq⟩ := Boundary.branch_target (h.boundaries _ hb) he
  have ok := (Bool.and_eq_true_iff.mp (h.boundaries t ht)).1
  simp only [inside,fits,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [← eq]
  exact ⟨t,ht,rfl,ok.1.1,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ok.2) ok.1.2.1⟩

end Oath.X64
