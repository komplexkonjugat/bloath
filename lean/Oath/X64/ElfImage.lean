import Oath.X64.ElfHeader

/- Section names alone confer no permissions. Match file offsets and
   virtual ranges to the loader's view before exposing code or constants. -/
namespace Oath.X64
set_option backward.match.sparseCases false

structure Layout where
  header : ElfHeader
  bias : Nat
  programs : List Segment
  sections : List Section

def Layout.loads (l : Layout) := l.programs.filter (·.kind == 1)
def Layout.tls (l : Layout) := l.programs.find? (·.kind == 7)
def Layout.named (l : Layout) (name : String) := l.sections.find? (·.named name)

def Layout.fileOffset (l : Layout) (v n : Nat) : Option Nat := do
  let p ← l.loads.find? (·.covers v n)
  p.fileOffset v n

theorem Layout.fileOffset_sound {l : Layout} (h : l.fileOffset v n = some off) :
    ∃ p ∈ l.loads, p.covers v n = true ∧ p.fileOffset v n = some off := by
  obtain ⟨p,hp,get⟩ := Option.bind_eq_some_iff.mp h
  have covered := List.find?_some hp
  exact ⟨p,List.mem_of_find?_eq_some hp,covered,get⟩

def Segment.backs (s : Section) (p : Segment) : Bool :=
  p.covers s.addr s.size &&
    (if s.nobits then p.addr+p.filesz ≤ s.addr else decide (p.fileOffset s.addr s.size = some s.offset))

def Layout.mapped (l : Layout) (s : Section) : Bool :=
  if !s.alloc then true
  else
    (!s.tls || l.tls.any (Segment.backs s)) &&
    ((s.tls && s.nobits) || l.loads.any fun p =>
      p.flags == (if s.exec then 5 else if s.write then 6 else 4) && p.backs s)

def Layout.programsOk (l : Layout) (size : Nat) : Bool :=
  l.programs.all (Segment.valid size l.bias) && pairs Segment.separated l.loads &&
  (l.programs.filter (·.kind == 2)).length == 1 &&
  (l.programs.filter (·.kind == 7)).length ≤ 1 &&
  l.tls.all (fun t => l.loads.any fun p =>
    p.flags == 6 && p.fileOffset t.addr t.filesz == some t.offset) &&
  l.programs.all fun p =>
    if p.kind == 6 then p.offset == l.header.phoff && p.filesz == l.header.phnum*56 &&
      p.memsz == p.filesz && l.fileOffset p.addr p.filesz == some p.offset
    else if p.kind == 0x6474e552 then l.loads.any fun q =>
      q.flags == 6 && q.covers p.addr p.memsz && q.fileOffset p.addr p.filesz == some p.offset
    else true

theorem Layout.loads_sound {l : Layout} (h : l.programsOk size = true) :
    (∀ p ∈ l.loads, p.kind = 1 ∧ p.offset+p.filesz ≤ size ∧ p.filesz ≤ p.memsz ∧
      p.addr+p.memsz+l.bias < 2^64 ∧ (p.flags = 4 ∨ p.flags = 5 ∨ p.flags = 6)) ∧
    l.loads.Pairwise (fun p q => p.addr+p.memsz ≤ q.addr ∧
      apart p.offset p.filesz q.offset q.filesz = true) := by
  simp only [programsOk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨all,sep⟩,_⟩,_⟩,_⟩,_⟩ := h
  constructor
  · intro p hp
    obtain ⟨mem,kind⟩ := List.mem_filter.mp hp
    have ok := List.all_eq_true.mp all p mem
    have one : p.kind = 1 := Nat.eq_of_beq_eq_true kind
    simp only [Segment.valid,one,fits,Bool.and_eq_true,decide_eq_true_eq,
      Bool.or_eq_true,Nat.beq_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨bound,_⟩,le⟩,hi⟩,_⟩,⟨⟨⟨⟨_,flags⟩,_⟩,_⟩,_⟩⟩ := ok
    exact ⟨one,bound,le,hi,or_assoc.mp flags⟩
  · apply (pairs_sound sep).imp
    intro p q ok
    simp only [Segment.separated,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.2⟩

def Layout.sectionKind (l : Layout) (sym str s : Section) : Bool :=
  let ro := s.flags == 2
  let rw := s.flags == 3
  let rx := s.flags == 6
  let shape := fun (kind entsize link : Nat) =>
    s.kind == kind && s.entsize == entsize && s.link == link
  if s.named ".text" then rx && shape 1 0 0 && s.size > 0
  else if s.named ".rodata" then s.alloc && !s.write && !s.exec && s.kind == 1
  else if s.named ".dynsym" then ro && shape 11 24 str.index && s.info == 1 && s.size ≥ 48
  else if s.named ".dynstr" then ro && shape 3 0 0
  else if s.named ".dynamic" then rw && shape 6 16 str.index &&
    l.programs.any (fun p => p.kind == 2 && p.addr == s.addr &&
      p.offset == s.offset && p.filesz == s.size)
  else if s.named ".rela.dyn" then ro && shape 4 24 sym.index && s.info == 0
  else if s.named ".rela.plt" then (ro || s.flags == 0x42) && shape 4 24 sym.index &&
    l.sections.any (fun t => (t.named ".got.plt" || t.named ".got") && t.index == s.info)
  else if s.named ".relr.dyn" then ro && shape 19 8 0
  else if s.named ".plt" || s.named ".plt.sec" then rx && s.kind == 1 &&
    s.size > 0 && s.size % 16 == 0 && (s.entsize == 0 || s.entsize == 16)
  else if s.named ".got" || s.named ".got.plt" then rw && s.kind == 1 &&
    s.size % 8 == 0 && s.addr % 8 == 0
  else if s.named ".gnu.version" then ro && shape 0x6fffffff 2 sym.index
  else if s.named ".gnu.version_r" then ro && shape 0x6ffffffe 0 str.index
  else if s.named ".gnu.hash" then ro && shape 0x6ffffff6 0 sym.index
  else if s.named ".init_array" then rw && shape 14 8 0
  else if s.named ".fini_array" then rw && shape 15 8 0
  else if s.named ".init" || s.named ".fini" then rx && s.kind == 1
  else if s.named ".tdata" then s.tls && s.kind == 1
  else if s.named ".tbss" then s.tls && s.nobits
  else !s.alloc || [1,7,8].contains s.kind

abbrev Tag := Nat × Nat

def tagValue (ds : List Tag) (key : Nat) : Option Nat :=
  (ds.find? fun t => t.1 == key).map Prod.snd

def Layout.tagged (l : Layout) (ds : List Tag) (name : String)
    (addrTag : Nat) (sizeTag : Option Nat := none) : Bool :=
  let s := l.named name
  tagValue ds addrTag == s.map Section.addr &&
    sizeTag.all (fun k => tagValue ds k == s.map Section.size)

-- Cross-check PT_DYNAMIC against the section view. Refuse alternate
-- relocation streams, text relocations, lazy PLT binding and versioned
-- definitions. A dependency name is a requirement on installation.
def Layout.dynamic (l : Layout) (a : Bytes) (str dyn : Section) : Option (List Tag) := do
  let ds ← dyn.rows a 16 fun _ i => do return (← a.u64 i,← a.u64 (i+8))
  guard (ds.getLast? == some (0,0) && pairs (fun d e => d.1 == 1 || d.1 != e.1) ds)
  guard (ds.all fun (k,v) =>
    if k == 1 then (str.stringAt a v).any (fun name => !name.isEmpty)
    else if k == 30 then v == 8 || v == 24 -- DF_BIND_NOW, optionally DF_STATIC_TLS
    else if k == 0x6ffffffb then v == 1
    else [0,2,3,5,6,7,8,9,10,11,12,13,20,23,24,25,26,27,28,35,36,37,
          0x6ffffef5,0x6ffffff0,0x6ffffffe,0x6fffffff,0x6ffffff9].contains k)
  guard (l.tagged ds ".dynsym" 6 && tagValue ds 11 == some 24 &&
    l.tagged ds ".dynstr" 5 (some 10) && l.tagged ds ".rela.dyn" 7 (some 8) &&
    tagValue ds 9 == (l.named ".rela.dyn").map (fun _ => 24) &&
    l.tagged ds ".relr.dyn" 36 (some 35) && tagValue ds 37 == (l.named ".relr.dyn").map (fun _ => 8) &&
    l.tagged ds ".rela.plt" 23 (some 2) && tagValue ds 20 == (l.named ".rela.plt").map (fun _ => 7) &&
    l.tagged ds ".gnu.hash" 0x6ffffef5 && l.tagged ds ".gnu.version" 0x6ffffff0 &&
    l.tagged ds ".gnu.version_r" 0x6ffffffe &&
    tagValue ds 0x6fffffff == (l.named ".gnu.version_r").map Section.info &&
    l.tagged ds ".init" 12 && l.tagged ds ".fini" 13 &&
    l.tagged ds ".init_array" 25 (some 27) && l.tagged ds ".fini_array" 26 (some 28))
  if (l.named ".rela.plt").isSome then
    let got ← l.named ".got.plt" <|> l.named ".got"
    guard (tagValue ds 3 == some got.addr &&
      [24,30,0x6ffffffb].any (fun k => (tagValue ds k).isSome))
  else guard ((tagValue ds 3).isNone && (l.named ".plt.sec").isNone)
  return ds

def Layout.read (a : Bytes) (bias : Nat) : Option Layout := do
  let h ← ElfHeader.read a
  let ps ← table a h.phoff h.phnum 56 (Segment.read a)
  let ss ← h.sections a
  let l : Layout := ⟨h,bias,ps,ss⟩
  let sym ← l.named ".dynsym"
  let str ← l.named ".dynstr"
  let _ ← l.named ".text"
  let _ ← l.named ".dynamic"
  Option.guard (fun x => str.stringTable a && ss.all (x.sectionKind sym str) &&
    x.programsOk a.size && ss.all x.mapped) l

theorem Layout.read_sound {bias : Nat} (h : read a bias = some l) :
    l.bias = bias ∧ ElfHeader.read a = some l.header ∧
    table a l.header.phoff l.header.phnum 56 (Segment.read a) = some l.programs ∧
    l.header.sections a = some l.sections ∧ l.programsOk a.size = true ∧
    ∀ s ∈ l.sections, l.mapped s = true := by
  simp only [read,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff] at h
  obtain ⟨_,head,_,prog,_,secs,_,_,_,_,_,_,_,_,rfl,ok⟩ := h
  simp only [Bool.and_eq_true] at ok
  exact ⟨rfl,head,prog,secs,ok.1.2,List.all_eq_true.mp ok.2⟩

structure Span where
  source : Section
  bytes : Bytes

def Section.immutable (exec : Bool) (s : Section) : Bool :=
  s.kind == 1 && s.alloc && !s.write && decide (s.exec = exec) && s.size > 0

def Layout.span (l : Layout) (a : Bytes) (exec : Bool) (s : Section) : Option Span :=
  if s.immutable exec && l.mapped s && decide (l.fileOffset s.addr s.size = some s.offset) then
    (a.slice s.offset s.size).map (Span.mk s)
  else none

def Layout.spans (l : Layout) (a : Bytes) (exec : Bool) :=
  (l.sections.filter (Section.immutable exec)).mapM (l.span a exec)

theorem mapM_origin {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) (mem : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases mem with
    | head => exact ⟨x,.head _,hz⟩
    | tail _ mem =>
      obtain ⟨w,hw,eq⟩ := ih hs mem
      exact ⟨w,.tail _ hw,eq⟩

theorem Layout.spans_sound {l : Layout} {a : Bytes} {span : Span}
    (h : l.spans a exec = some xs) (mem : span ∈ xs) :
    span.source ∈ l.sections ∧ span.source.write = false ∧ span.source.exec = exec ∧
    l.mapped span.source = true ∧ l.fileOffset span.source.addr span.source.size = some span.source.offset ∧
    span.source.offset+span.source.size ≤ a.size ∧ span.bytes.size = span.source.size ∧
    span.bytes = a.extract span.source.offset (span.source.offset+span.source.size) ∧
    ∃ p ∈ l.loads, p.flags = (if exec then 5 else 4) ∧
      p.fileOffset span.source.addr span.source.size = some span.source.offset := by
  obtain ⟨s,hs,get⟩ := mapM_origin h mem
  unfold Layout.span at get
  split at get
  next ok =>
    obtain ⟨bs,read,rfl⟩ := Option.map_eq_some_iff.mp get
    obtain ⟨le,_,len,eq,_⟩ := Bytes.slice_sound read
    simp only [Section.immutable,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨kind,alloc⟩,ro⟩,x⟩,_⟩,mapped⟩,off⟩ := ok
    refine ⟨(List.mem_filter.mp hs).1,ro,x,mapped,off,le,len,eq,?_⟩
    have file : s.nobits = false := by
      rw [Section.nobits,Nat.eq_of_beq_eq_true kind]; rfl
    simp only [Layout.mapped,alloc,file,Bool.not_true,Bool.and_false,Bool.false_or,
      Bool.and_eq_true,Bool.false_eq_true,ite_false] at mapped
    obtain ⟨p,hp,both⟩ := List.any_eq_true.mp mapped.2
    rw [Bool.and_eq_true] at both
    have flags := Nat.eq_of_beq_eq_true both.1
    rw [x,ro] at flags
    have backs := both.2
    simp only [Segment.backs,file,Bool.false_eq_true,ite_false,Bool.and_eq_true] at backs
    exact ⟨p,hp,flags,of_decide_eq_true backs.2⟩
  next => contradiction

end Oath.X64
