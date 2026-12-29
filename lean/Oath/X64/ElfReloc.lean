import Oath.X64.ElfImage

/- The dynamic symbol table is indexed in file order. Imported services
   retain binding, type, provider and version as installation obligations;
   they are never assigned an address by guessing a nearby symbol. -/
namespace Oath.X64
set_option backward.match.sparseCases false

structure Version where
  index : Nat
  provider : Octets
  name : Octets

private def xorLow (x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (x+y)%2 + 2*xorLow (x/2) (y/2) n

-- ELF version hashes fold the high nibble into bits 4 through 7.
def versionHash (name : Octets) : Nat :=
  name.foldl (fun h c =>
    let v := h*16+c.toNat
    (v % 2^28)/256*256 + xorLow (v/16) (v/2^28) 4 * 16 + v%16) 0

def Layout.versions (l : Layout) (a : Bytes) (str : Section) (ds : List Tag) :
    Option (List Version) := do
  let some s := l.named ".gnu.version_r" | return []
  guard ((l.named ".gnu.version").isSome && s.info > 0 && s.info*16 ≤ s.size)
  let groups ← table a s.offset s.info 16 fun i pos => do
    let count ← a.u16 (pos+2)
    let file ← a.u32 (pos+4)
    let provider ← str.stringAt a file
    let start := pos + (← a.u32 (pos+8))
    guard ((← a.u16 pos) == 1 && count > 0 && !provider.isEmpty && ds.contains (1,file) &&
      (← a.u32 (pos+12)) == (if i+1 == s.info then 0 else 16) &&
      start ≥ s.offset+16*s.info && fits (s.offset+s.size) start (count*16))
    table a start count 16 fun j v => do
      let idx ← a.u16 (v+6)
      let name ← str.stringAt a (← a.u32 (v+8))
      guard (idx ≥ 2 && idx < 32768 && !name.isEmpty && (← a.u16 (v+4)) == 0 &&
        (← a.u32 v) == versionHash name && (← a.u32 (v+12)) == (if j+1 == count then 0 else 16))
      return Version.mk idx provider name
  let vs := groups.flatten
  guard (pairs (fun x y => x.index != y.index) vs && 16*(s.info+vs.length) == s.size)
  return vs

structure Symbol where
  index : Nat
  name : Octets
  binding : Nat
  kind : Nat
  visibility : Nat
  shndx : Nat
  value : Nat
  size : Nat
  version : Option Version

def Symbol.exported (s : Symbol) : Bool := s.shndx != 0 && s.kind == 2

def Symbol.inText (text : Section) (s : Symbol) : Bool :=
  s.binding == 1 && (s.visibility == 0 || s.visibility == 3) && s.kind == 2 &&
    s.shndx == text.index && s.size > 0 && text.covers s.value s.size

def Symbol.valid (l : Layout) (text : Section) (s : Symbol) : Bool :=
  if s.index == 0 then s.name.isEmpty && s.version.isNone &&
    [s.binding,s.kind,s.visibility,s.shndx,s.value,s.size].all (· == 0)
  else !s.name.isEmpty &&
    if s.shndx == 0 then
      s.value == 0 && s.size == 0 && s.visibility == 0 &&
      ((s.binding == 1 && [1,2,6].contains s.kind) ||
       (s.binding == 2 && ((s.kind == 2 && decide (s.name = ascii "__cxa_finalize")) ||
         (s.kind == 0 && ["__gmon_start__","_ITM_registerTMCloneTable","_ITM_deregisterTMCloneTable"].any
           (fun name => decide (s.name = ascii name))))))
    else s.version.isNone && s.binding == 1 && s.size > 0 &&
      if s.kind == 2 then s.inText text
      else (s.visibility == 2 || s.visibility == 3) && l.sections.any fun sec =>
        sec.index == s.shndx && sec.alloc &&
        if s.kind == 6 then sec.tls && l.tls.any (fun t =>
          fits t.memsz s.value s.size && sec.covers (t.addr+s.value) s.size)
        else s.kind == 1 && !sec.tls && !sec.exec && sec.covers s.value s.size

def Symbol.separated (s t : Symbol) : Bool :=
  decide (s.name ≠ t.name) &&
    (!s.exported || !t.exported || apart s.value s.size t.value t.size)

def Symbol.read (a : Bytes) (str : Section) (vers : Option Section) (vs : List Version)
    (index pos : Nat) : Option Symbol := do
  let id ← a.u32 pos
  let name ← str.stringAt a id
  let info ← a.u8 (pos+4)
  let shndx ← a.u16 (pos+6)
  let ver ← match vers with
    | none => some (if index == 0 then 0 else 1)
    | some s => a.u16 (s.offset+2*index)
  guard (if index == 0 then id == 0 && ver == 0 else ver == 1 || (shndx == 0 && ver ≥ 2))
  let version ← if ver < 2 then some none else
    (vs.find? (·.index == ver)).map some
  return ⟨index,name,info/16,info%16,← a.u8 (pos+5),shndx,← a.u64 (pos+8),← a.u64 (pos+16),version⟩

def Symbol.hash (s : Symbol) : Nat :=
  s.name.foldl (fun h c => (33*h + c.toNat) % 2^32) 5381

def bitSet (word bit : Nat) : Bool := word / 2^bit % 2 == 1

-- Each defined symbol must also be reachable through the loader's
-- GNU hash table. Validate both the bloom filter and bucket chains.
def checkHash (a : Bytes) (s : Section) (syms : List Symbol) : Option Unit := do
  guard (s.size ≥ 16)
  let buckets ← a.u32 s.offset
  let first ← a.u32 (s.offset+4)
  let words ← a.u32 (s.offset+8)
  let shift ← a.u32 (s.offset+12)
  let bloom := s.offset+16
  let heads := bloom+8*words
  let chain := heads+4*buckets
  guard (buckets > 0 && powerOfTwo words && shift < 32 && first > 0 && first < syms.length &&
    chain+4*(syms.length-first) == s.offset+s.size &&
    syms.all fun y => (y.index < first) == (y.shndx == 0))
  let defs := syms.drop first
  let _ ← table a heads buckets 4 fun b off => do
    let head ← a.u32 off
    match defs.find? (fun y => y.hash % buckets == b) with
    | none => guard (head == 0) -- STN_UNDEF denotes an empty bucket.
    | some y => guard (head == y.index)
  let _ ← defs.mapM fun y => do
    let h := y.hash
    let bits ← a.u64 (bloom+8*(h/64%words))
    let c ← a.u32 (chain+4*(y.index-first))
    let next := defs.find? (·.index == y.index+1)
    let last := next.all (fun z => z.hash%buckets != h%buckets)
    guard (bitSet bits (h%64) && bitSet bits (h/2^shift%64) && c/2 == h/2 &&
      (c%2 == 1) == last &&
      (!last || !defs.any fun z => z.index > y.index && z.hash%buckets == h%buckets))

def Layout.symbols (l : Layout) (a : Bytes) (ds : List Tag) (text str : Section) :
    Option (List Symbol) := do
  let sym ← l.named ".dynsym"
  let vs ← l.versions a str ds
  let vers := l.named ".gnu.version"
  guard (vers.all (fun v => v.size == 2*(sym.size/24)))
  let rows ← sym.rows a 24 (Symbol.read a str vers vs)
  let ys ← Option.guard (fun xs => xs.all (Symbol.valid l text) && pairs Symbol.separated xs) rows
  checkHash a (← l.named ".gnu.hash") ys
  return ys

theorem Layout.symbols_sound {l : Layout} (h : l.symbols a ds text str = some ys) :
    (∀ y ∈ ys, y.valid l text = true) ∧
    ys.Pairwise (fun s t => s.name ≠ t.name ∧
      (s.exported = true → t.exported = true → apart s.value s.size t.value t.size = true)) := by
  simp only [symbols,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨rfl,ok⟩,_,_,_,_,rfl⟩ := h
  rw [Bool.and_eq_true] at ok
  refine ⟨List.all_eq_true.mp ok.1,(pairs_sound ok.2).imp ?_⟩
  intro s t sep
  rw [Symbol.separated,Bool.and_eq_true] at sep
  exact ⟨of_decide_eq_true sep.1,fun hs ht => by simpa only [hs,ht,Bool.not_true,
    Bool.false_or] using sep.2⟩

inductive Target where
  | image (address : Nat) -- link-time VA, before addition of the load bias
  | service (symbol : Symbol)
  | tlsModule (offset : Nat)
  | tlsOffset (offset : Nat)
  | tlsImport (symbol : Symbol)

structure Relocation where
  site : Nat
  kind : Nat
  target : Target
  plt : Option Nat

-- Reserve the second word of a local dynamic TLS descriptor as well.
def Relocation.width (r : Relocation) := if r.kind == 16 then 16 else 8
def Relocation.separated (r t : Relocation) := apart r.site r.width t.site t.width

def Layout.writable (l : Layout) (site width : Nat) : Bool :=
  site % 8 == 0 &&
  (l.loads.any fun p => p.flags == 6 && p.covers site width) &&
  (l.sections.any fun s => s.alloc && s.write && !s.tls && s.kind != 6 && s.covers site width)

def Layout.got (l : Layout) (site width : Nat) : Bool :=
  l.sections.any fun s => (s.named ".got" || s.named ".got.plt") && s.covers site width

/-- Add a two's-complement field of the given width without truncation. -/
def displacement (base raw bits : Nat) : Option Nat := do
  let modulus := 2^bits
  guard (raw < modulus && base < 2^64)
  if raw < modulus/2 then
    guard (base+raw < 2^64)
    return base+raw
  guard (modulus-raw ≤ base)
  return base-(modulus-raw)

def Layout.relative (l : Layout) (site addr : Nat) : Option Relocation := do
  guard (l.writable site 8 && addr < 2^63 && l.loads.any (·.covers addr 1))
  return ⟨site,8,.image addr,none⟩

-- The first transfer of a PLT entry must dereference precisely this
-- relocation, including the RIP displacement after an optional ENDBR64.
def Layout.stub (l : Layout) (a : Bytes) (index site : Nat) : Option Nat := do
  let sec := l.named ".plt.sec"
  let p ← sec <|> l.named ".plt"
  let addr := p.addr + 16*(if sec.isSome then index else index+1)
  guard (p.covers addr 16)
  let off ← l.fileOffset addr 16
  let start := if sec.isSome then 4 else 0
  if sec.isSome then guard ((← a.u32 off) == 0xfa1e0ff3)
  let skip := if (← a.u8 (off+start)) == 0xf2 then start+1 else start
  guard ((← a.u16 (off+skip)) == 0x25ff &&
    displacement (addr+skip+6) (← a.u32 (off+skip+2)) 32 == some site)
  return addr

def Layout.resolve (l : Layout) (a : Bytes) (syms : List Symbol)
    (plt : Bool) (index site kind sym add : Nat) : Option Relocation := do
  guard (l.writable site 8 && (kind == 7) == plt)
  if kind == 8 then
    guard (sym == 0)
    l.relative site add
  else if kind == 16 then
    let tls ← l.tls
    guard (sym == 0 && add == 0 && l.got site 16 && l.writable site 16)
    let off ← l.fileOffset site 16
    let delta ← a.u64 (off+8)
    guard (delta < tls.memsz)
    return ⟨site,kind,.tlsModule delta,none⟩
  else if kind == 18 && sym == 0 then
    let tls ← l.tls
    guard (add < tls.memsz)
    return ⟨site,kind,.tlsOffset add,none⟩
  else
    guard (sym != 0)
    let y ← syms.find? (·.index == sym)
    -- A default-visible definition can be preempted. Never resolve a
    -- symbol-based relocation to that definition in the local image.
    guard (y.shndx == 0 || y.visibility == 2 || y.visibility == 3)
    if kind == 18 then
      guard (y.kind == 6)
      if y.shndx == 0 then
        guard (add == 0)
        return ⟨site,kind,.tlsImport y,none⟩
      let delta ← displacement y.value add 64
      guard (inside y.value y.size delta 1)
      return ⟨site,kind,.tlsOffset delta,none⟩
    guard (y.kind != 6)
    let stub ← match kind with
      | 1 => some none
      | 6 => do guard (add == 0 && l.got site 8); pure none
      | 7 => do
        let rel ← l.named ".rela.plt"
        guard (add == 0 && y.kind == 2 && l.got site 8 &&
          l.sections.any (fun s => s.index == rel.info && s.covers site 8))
        pure (some (← l.stub a index site))
      | _ => none
    if y.shndx == 0 then
      guard (add == 0)
      return ⟨site,kind,.service y,stub⟩
    let dest ← displacement y.value add 64
    guard (inside y.value y.size dest 1 && l.loads.any (·.covers dest 1))
    return ⟨site,kind,.image dest,stub⟩

def Layout.rela (l : Layout) (a : Bytes) (syms : List Symbol) (plt : Bool) :
    Option (List Relocation) := do
  let some r := l.named (if plt then ".rela.plt" else ".rela.dyn") | return []
  if plt then
    let sec := l.named ".plt.sec"
    let p ← sec <|> l.named ".plt"
    guard (p.size == 16*(r.size/24 + (if sec.isSome then 0 else 1)))
  r.rows a 24 fun i pos => do
    let info ← a.u64 (pos+8)
    l.resolve a syms plt i (← a.u64 pos) (info%2^32) (info/2^32) (← a.u64 (pos+16))

-- RELR direct entries set the next base. Each tagged bitmap describes
-- exactly 63 subsequent words, including any unset leading/trailing bits.
def unpackRelr (state : Option Nat × List Nat) (word : Nat) :
    Option (Option Nat × List Nat) := do
  if word % 2 == 0 then
    guard (word % 8 == 0 && word+8 < 2^64 && state.1.all (· ≤ word))
    return (some (word+8),word::state.2)
  let base ← state.1
  guard (base+63*8 < 2^64)
  let out := (List.range 63).foldl (fun xs i =>
    if bitSet word (i+1) then (base+8*i)::xs else xs) state.2
  return (some (base+63*8),out)

def Layout.relr (l : Layout) (a : Bytes) : Option (List Relocation) := do
  let some r := l.named ".relr.dyn" | return []
  let words ← r.rows a 8 (fun _ => a.u64)
  let (_,sites) ← words.foldlM unpackRelr (none,[])
  sites.reverse.mapM fun site => do
    let off ← l.fileOffset site 8
    l.relative site (← a.u64 off)

def Target.valid (l : Layout) : Target → Bool
  | .image dest => l.loads.any (·.covers dest 1)
  | .service y => y.shndx == 0 && !y.name.isEmpty && y.kind != 6
  | .tlsOffset off | .tlsModule off => l.tls.any (fun t => off < t.memsz)
  | .tlsImport y => y.shndx == 0 && !y.name.isEmpty && y.kind == 6

def Relocation.valid (l : Layout) (r : Relocation) : Bool :=
  l.writable r.site r.width && [1,6,7,8,16,18].contains r.kind &&
    (r.kind == 7) == r.plt.isSome && r.target.valid l

def Layout.relocations (l : Layout) (a : Bytes) (ds : List Tag) (syms : List Symbol) :
    Option (List Relocation) := do
  let dyn ← l.rela a syms false
  let plt ← l.rela a syms true
  let relr ← l.relr a
  guard ((tagValue ds 0x6ffffff9).all (fun n => n ≤ dyn.length && (dyn.take n).all (·.kind == 8)))
  let rs := dyn ++ plt ++ relr
  Option.guard (fun xs => pairs Relocation.separated xs && xs.all (Relocation.valid l)) rs

theorem Layout.relocations_sound {l : Layout} (h : l.relocations a ds syms = some rs) :
    rs.Pairwise (fun r t => apart r.site r.width t.site t.width = true) ∧
    ∀ r ∈ rs, r.target.valid l = true ∧ ∃ p ∈ l.loads, p.flags = 6 ∧ p.covers r.site r.width = true := by
  simp only [relocations,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,_,_,rfl,ok⟩ := h
  rw [Bool.and_eq_true] at ok
  refine ⟨pairs_sound ok.1,?_⟩
  intro r mem
  have hr := List.all_eq_true.mp ok.2 r mem
  simp only [Relocation.valid,writable,Bool.and_eq_true] at hr
  obtain ⟨p,hp,both⟩ := List.any_eq_true.mp hr.1.1.1.1.2
  rw [Bool.and_eq_true] at both
  exact ⟨hr.2,p,hp,Nat.eq_of_beq_eq_true both.1,both.2⟩

end Oath.X64
