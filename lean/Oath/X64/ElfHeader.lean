import Oath.X64.Bytes

/- Linux AMD64 shared objects, with ordinary (non-extended) section
   indices. Offsets and virtual addresses remain separate throughout. -/
namespace Oath.X64
set_option backward.match.sparseCases false

def inside (base size addr width : Nat) : Bool :=
  base ≤ addr && fits (base+size) addr width

def apart (a n b m : Nat) : Bool :=
  n == 0 || m == 0 || a+n ≤ b || b+m ≤ a

def pairs (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (p x) && pairs p xs

theorem pairs_sound {p : α → α → Bool} {xs : List α} (ok : pairs p xs = true) :
    xs.Pairwise (fun x y => p x y = true) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [pairs,Bool.and_eq_true] at ok
    exact .cons (List.all_eq_true.mp ok.1) (ih ok.2)

def powerOfTwo (n : Nat) : Bool := n == 2^n.log2

def table (a : Bytes) (base count stride : Nat) (read : Nat → Nat → Option α) :
    Option (List α) := do
  guard (stride > 0 && fits a.size base (count*stride))
  (List.range count).mapM fun i => read i (base+i*stride)

structure ElfHeader where
  phoff : Nat
  phnum : Nat
  shoff : Nat
  shnum : Nat
  shstr : Nat

def ElfHeader.valid (h : ElfHeader) (size : Nat) : Bool :=
  0 < h.phnum && h.phnum < 0xffff && 0 < h.shstr && h.shstr < h.shnum && h.shnum < 0xff00 &&
  64 ≤ h.phoff && h.phoff % 8 == 0 && fits size h.phoff (56*h.phnum) &&
  64 ≤ h.shoff && h.shoff % 8 == 0 && fits size h.shoff (64*h.shnum) &&
  apart h.phoff (56*h.phnum) h.shoff (64*h.shnum)

def ElfHeader.profile (a : Bytes) : Option Unit := do
  let ident ← a.u64 0
  guard (ident == 0x00010102464c457f || ident == 0x03010102464c457f)
  guard ((← a.u64 8) == 0 && (← a.u16 16) == 3 && (← a.u16 18) == 62 &&
    (← a.u32 20) == 1 && (← a.u64 24) == 0 && (← a.u32 48) == 0 &&
    (← a.u16 52) == 64 && (← a.u16 54) == 56 && (← a.u16 58) == 64)

def ElfHeader.read (a : Bytes) : Option ElfHeader := do
  profile a
  let h : ElfHeader := ⟨← a.u64 32, ← a.u16 56, ← a.u64 40, ← a.u16 60, ← a.u16 62⟩
  guard (h.valid a.size)
  return h

structure Segment where
  kind : Nat
  flags : Nat
  offset : Nat
  addr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat

def Segment.read (a : Bytes) (_ i : Nat) : Option Segment := do
  return ⟨← a.u32 i, ← a.u32 (i+4), ← a.u64 (i+8), ← a.u64 (i+16),
    ← a.u64 (i+32), ← a.u64 (i+40), ← a.u64 (i+48)⟩

def Segment.covers (p : Segment) (addr width : Nat) : Bool :=
  inside p.addr p.memsz addr width

/-- No file position exists for the zero-filled tail. -/
def Segment.fileOffset (p : Segment) (addr width : Nat) : Option Nat :=
  if inside p.addr p.filesz addr width && fits (p.offset+p.filesz) (p.offset+(addr-p.addr)) width
  then some (p.offset+(addr-p.addr)) else none

theorem Segment.fileOffset_sound {p : Segment} (h : p.fileOffset v n = some off) :
    p.addr ≤ v ∧ v+n ≤ p.addr+p.filesz ∧ off = p.offset+(v-p.addr) ∧
    off+n ≤ p.offset+p.filesz ∧ off+n < 2^64 := by
  unfold fileOffset at h
  split at h
  next ok =>
    cases h
    simp only [inside,fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2.1,rfl,ok.2⟩
  next => contradiction

def Segment.valid (size bias : Nat) (p : Segment) : Bool :=
  fits size p.offset p.filesz && p.filesz ≤ p.memsz && p.addr+p.memsz+bias < 2^64 &&
  (p.align == 0 || (powerOfTwo p.align && p.addr % p.align == p.offset % p.align)) &&
  match p.kind with
  | 1 => -- PT_LOAD. A writable tail may be filled with zero at installation.
    p.memsz > 0 && (p.flags == 4 || p.flags == 5 || p.flags == 6) &&
    (p.flags == 6 || p.filesz == p.memsz) && p.align ≥ 4096 && bias % p.align == 0
  | 2 => p.flags == 6 && p.filesz == p.memsz -- PT_DYNAMIC
  | 7 => p.flags == 4 && p.memsz > 0 && p.align > 0 -- PT_TLS
  | 4 | 6 | 0x6474e550 | 0x6474e552 | 0x6474e553 => p.flags == 4
  | 0x6474e551 => p.flags == 6 && p.filesz == 0 && p.memsz == 0 -- GNU_STACK
  | _ => false

-- LOADs are ordered by virtual address. Disjoint bytes alone would
-- still allow remapping the last page with different permissions.
def Segment.separated (p q : Segment) : Bool :=
  p.addr+p.memsz ≤ q.addr && (p.addr+p.memsz+4095)/4096 ≤ q.addr/4096 &&
  apart p.offset p.filesz q.offset q.filesz

structure Section where
  index : Nat
  name : Octets
  kind : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  align : Nat
  entsize : Nat

def Section.read (a : Bytes) (index i : Nat) : Option Section := do
  return ⟨index,[],← a.u32 (i+4),← a.u64 (i+8),← a.u64 (i+16),← a.u64 (i+24),
    ← a.u64 (i+32),← a.u32 (i+40),← a.u32 (i+44),← a.u64 (i+48),← a.u64 (i+56)⟩

def Section.named (s : Section) (name : String) : Bool := decide (s.name = ascii name)
def Section.write (s : Section) : Bool := s.flags % 2 == 1
def Section.alloc (s : Section) : Bool := s.flags / 2 % 2 == 1
def Section.exec (s : Section) : Bool := s.flags / 4 % 2 == 1
def Section.tls (s : Section) : Bool := s.flags / 1024 % 2 == 1
def Section.nobits (s : Section) : Bool := s.kind == 8
def Section.covers (s : Section) (addr width : Nat) := inside s.addr s.size addr width

def Section.stringTable (a : Bytes) (s : Section) : Bool :=
  s.kind == 3 && s.size > 0 && fits a.size s.offset s.size &&
    a.u8 s.offset == some 0 && a.u8 (s.offset+s.size-1) == some 0

def Section.stringAt (s : Section) (a : Bytes) (idx : Nat) :=
  a.cstring (s.offset+idx) (s.offset+s.size)

def Section.rows (s : Section) (a : Bytes) (stride : Nat) (read : Nat → Nat → Option α) :
    Option (List α) := do
  guard (s.entsize == stride && s.size % stride == 0)
  table a s.offset (s.size/stride) stride read

def Section.valid (h : ElfHeader) (size : Nat) (s : Section) : Bool :=
  if s.index == 0 then
    s.name.isEmpty && [s.kind,s.flags,s.addr,s.offset,s.size,s.link,s.info,s.align,s.entsize].all (· == 0)
  else
    !s.name.isEmpty && s.kind != 0 && s.link < h.shnum && s.addr+s.size < 2^64 &&
    (s.align == 0 || (powerOfTwo s.align && s.addr % s.align == 0)) &&
    (s.entsize == 0 || s.size % s.entsize == 0) &&
    (!s.exec || (s.alloc && !s.write && s.kind == 1)) &&
    (!s.tls || (s.alloc && s.write && (s.nobits || s.kind == 1))) &&
    (s.alloc || s.addr == 0) &&
    (if s.nobits then s.write && s.alloc && s.offset ≤ size
     else fits size s.offset s.size && 64 ≤ s.offset &&
       apart s.offset s.size h.phoff (56*h.phnum) &&
       apart s.offset s.size h.shoff (64*h.shnum))

def Section.separated (s t : Section) : Bool :=
  decide (s.name ≠ t.name) &&
  (s.nobits || t.nobits || apart s.offset s.size t.offset t.size) &&
  -- .tbss denotes per-thread storage, not a second LOAD mapping.
  (!s.alloc || !t.alloc || (s.tls && s.nobits) != (t.tls && t.nobits) ||
    apart s.addr s.size t.addr t.size)

def ElfHeader.sections (h : ElfHeader) (a : Bytes) : Option (List Section) := do
  let str ← Section.read a h.shstr (h.shoff+64*h.shstr)
  guard (str.stringTable a && str.flags == 0)
  let sections ← table a h.shoff h.shnum 64 fun j i => do
    let s ← Section.read a j i
    let id ← a.u32 i
    guard (j != 0 || id == 0)
    let name ← str.stringAt a id
    return {s with name}
  guard (sections.all (Section.valid h a.size) && pairs Section.separated sections)
  return sections

end Oath.X64
