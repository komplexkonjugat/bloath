import Oath.X64

namespace Checks.X64Elf
open Oath.X64
set_option backward.match.sparseCases false

/- Independent little-endian fixture writer. Three LOADs at distinct
   biases within the file, one PT_DYNAMIC, one TLS template. The second
   block of twice follows a return; it calls through the GOT and PLT. -/
def put (n x : Nat) : Octets := (List.range n).map fun i => (x/256^i).toUInt8
def w := put 2
def d := put 4
def q := put 8
def zeros (n : Nat) : Octets := List.replicate n 0

def header := q 0x00010102464c457f ++ q 0 ++ w 3 ++ w 62 ++ d 1 ++ q 0 ++ q 64 ++
  q 0x4a8 ++ d 0 ++ w 64 ++ w 56 ++ w 5 ++ w 64 ++ w 14 ++ w 13

def ph (kind flags off addr size align : Nat) :=
  d kind ++ d flags ++ q off ++ q addr ++ q addr ++ q size ++ q size ++ q align

def programs := ph 1 4 0 0 0x288 4096 ++ ph 1 5 0x290 0x1290 64 4096 ++
  ph 1 6 0x300 0x2300 0x138 4096 ++ ph 2 6 0x358 0x2358 224 8 ++ ph 7 4 0x350 0x2350 8 8

def sh (name kind flags addr off size link info align stride : Nat) :=
  d name ++ d kind ++ q flags ++ q addr ++ q off ++ q size ++ d link ++ d info ++ q align ++ q stride

def sections := zeros 64 ++
  sh 1 11 2 0x158 0x158 96 2 1 8 24 ++ sh 9 3 2 0x1b8 0x1b8 22 0 0 1 0 ++
  sh 17 0x6ffffff6 2 0x1d0 0x1d0 32 1 0 8 0 ++
  sh 27 4 2 0x1f0 0x1f0 120 1 0 8 24 ++ sh 37 4 0x42 0x268 0x268 24 1 10 8 24 ++
  sh 47 1 2 0x280 0x280 8 0 0 8 0 ++ sh 55 1 6 0x1290 0x290 17 0 0 16 0 ++
  sh 61 1 6 0x12b0 0x2b0 32 0 0 16 16 ++ sh 66 1 3 0x2300 0x300 48 0 0 8 0 ++
  sh 71 1 3 0x2330 0x330 32 0 0 8 0 ++ sh 80 1 0x403 0x2350 0x350 8 0 0 8 0 ++
  sh 87 6 3 0x2358 0x358 224 2 0 8 16 ++ sh 96 3 0 0 0x438 106 0 0 1 0

def strings (names : List String) : Octets := 0 :: names.flatMap (fun n => ascii n ++ [0])

def symbols := zeros 24 ++ d 1 ++ [18,0] ++ zeros 18 ++ d 9 ++ [18,0] ++ zeros 18 ++
  d 16 ++ [18,3] ++ w 7 ++ q 0x1290 ++ q 17 ++ strings ["_setjmp","memset","twice"] ++ zeros 2 ++
  d 1 ++ d 3 ++ d 1 ++ d 5 ++ q 0x1000000000000002 ++ d 3 ++ d 0x10752781

def rela (site kind sym add : Nat) := q site ++ d kind ++ d sym ++ q add

def relocations := rela 0x2300 18 0 1 ++ rela 0x2308 6 1 0 ++ rela 0x2310 8 0 0x280 ++
  rela 0x2318 1 3 0 ++ rela 0x2320 16 0 0 ++ rela 0x2348 7 2 0

def body : Octets := [0x75,3,0x89,0xf8,0xc3,0xff,0x15] ++ d 0x106d ++ [0xe8] ++ d 0x20 ++ [0xc3]

def dynamic := [6,0x158,11,24,5,0x1b8,10,22,7,0x1f0,8,120,9,24,23,0x268,2,24,3,0x2330,
  20,7,0x6ffffef5,0x1d0,30,8,0,0].flatMap q

def fixture : Bytes := (header ++ programs ++ symbols ++ relocations ++ q 42 ++ zeros 8 ++
  body ++ zeros 31 ++ [0xff,0x25] ++ d 0x1082 ++ zeros 10 ++ zeros 48 ++
  zeros 48 ++ q 0x2358 ++ zeros 24 ++ q 0 ++ dynamic ++
  strings [".dynsym",".dynstr",".gnu.hash",".rela.dyn",".rela.plt",".rodata",".text",".plt",
    ".got",".got.plt",".tdata",".dynamic",".shstrtab"] ++ zeros 6 ++ sections).toArray

def service (e : ElfImage) (site : Nat) (plt : Option Nat) (name : String) : Bool :=
  e.relocations.any fun r => r.site == site && r.plt == plt &&
    match r.target with
    | .service y => decide (y.name = ascii name)
    | _ => false

def sample : Bool :=
  (decodeElf fixture (ascii "twice") 0x100000).any fun e =>
    e.layout.sections.length == 14 && e.exports.length == 1 && e.entry.value == 0x1290 &&
    decide (e.body.toList = body) && e.branchTargets == [0x1295] &&
    e.executable.map (·.source.addr) == [0x1290,0x12b0] &&
    e.constants.map (·.source.addr) == [0x280] &&
    e.relocations.map (·.kind) == [18,6,8,1,16,7] &&
    service e 0x2308 none "_setjmp" && service e 0x2348 (some 0x12c0) "memset" &&
    e.relocations.any (fun r => r.target matches .tlsOffset 1) &&
    e.relocations.any (fun r => r.target matches .tlsModule 0) &&
    e.relocations.any (fun r => r.target matches .image 0x280) &&
    e.relocations.any (fun r => r.target matches .image 0x1290)

-- Single-field changes to the complete image. In particular, changing
-- only STV_PROTECTED to DEFAULT would make the local R_X86_64_64 preemptible.
def mutations : List (Nat × Nat) :=
  [(0,0),(4,1),(5,2),(6,2),(16,2),(18,3),(20,2),(54,55),(58,63),(63,1),
   (64+32,0xff),(120+4,7),(120+17,2),(120+9,0x12),(120+48,3),
   (0x4a8+7*64+25,0xff),(0x4a8+7*64+8,7),(0x4a8+6*64+8,3),(0x4a8+4*64+40,2),
   (0x1f0+8,42),(0x1f0+1,0x80),(0x208,0),(0x208+12,9),(0x220+17,0x80),
   (0x238,0x28),(0x268+8,6),(0x268+12,0),(0x2c2,0x80),(0x358+8,0),
   (0x1a0+5,0),(0x1a0+4,34),(0x1a0+6,6),(0x1a0+16,0),(0x1a0+16,18),
   (0x1a0,1),(0x1b8+21,1),(0x1d0+24,0),(0x291,4)]

-- Keep the full four displacement bytes in each near transfer. Short
-- input alone would already make the old rel32 reader fail.
def overriddenBody : Bytes :=
  #[0x66,0x0f,0x84,0,0,0,0,0x66,0xe9,0,0,0,0,0x90,0x90,0x90,0xc3]

def overriddenTransfers : List Bytes :=
  [#[0x66,0xe8,0,0,0,0], #[0x66,0xe9,0,0,0,0], #[0x66,0x0f,0x84,0,0,0,0],
   #[0x66,0x40,0xe8,0,0,0,0], #[0x66,0xeb,0], #[0x66,0x75,0],
   #[0x66,0xff,0x15,0,0,0,0], #[0x66,0xff,0x25,0,0,0,0], #[0x66,0xc3], #[0x66,0xc9],
   overriddenBody]

def refused : Bool :=
  let patched := fixture.extract 0 0x290 ++ overriddenBody ++ fixture.extract (0x290+body.length)
  patched.size == fixture.size && (decodeElf patched (ascii "twice")).isNone &&
  (decodeElf fixture (ascii "missing")).isNone && (decodeElf fixture (ascii "_setjmp")).isNone &&
  (decodeElf fixture (ascii "twice") (2^64-4096)).isNone &&
  (decodeElf (fixture.extract 0 (fixture.size-1)) (ascii "twice")).isNone &&
  (decodeElf (fixture.extract 0 340) (ascii "twice")).isNone &&
  mutations.all (fun (i,b) => (decodeElf (fixture.setIfInBounds i b.toUInt8) (ascii "twice")).isNone)

/- Real Blood 0.0.28, LLVM 21, Linux x86-64, --release --emit cdylib --opt 3.
   The example package exports just `@export("twice") pub fn twice(x: u32) -> u32 { x + x }`.
   Keep the independently measured coordinates here instead of shipping
   the runtime binary. Supply the complete file via OATH_X64_TWICE. -/
def bloodTwice (a : Bytes) : Bool :=
  (decodeElf a (ascii "twice") 0x100000).any fun e =>
    a.size == 84256 && e.layout.sections.length == 31 && e.layout.loads.length == 4 &&
    e.executable.map (·.source.addr) == [0x3464,0x3480,0x34c0,0x14c00] &&
    e.constants.map (·.source.addr) == [0xf30,0x14e8,0x1be8,0x23fc,0x2418] &&
    decide (e.exports.map Symbol.name = ["blood_thread_enter","blood_thread_leave","blood_last_trap_code",
      "blood_last_trap_msg","blood_cdylib_last_trap","twice"].map ascii) &&
    e.exports.map (fun y => (y.value,y.size)) ==
      [(0x4840,13),(0x4850,15),(0x4860,24),(0x4880,25),(0x48a0,32),(0x7080,267)] &&
    e.symbols.length == 49 && e.relocations.map (·.kind) ==
      [16] ++ List.replicate 36 6 ++ List.replicate 7 7 ++ [8,8,8] &&
    e.relocations.map (·.site) == [0x15e78] ++ (List.range 36).map (fun i => 0x15e88+i*8) ++
      (List.range 7).map (fun i => 0x15fc0+i*8) ++ [0x15c98,0x15ca0,0x16ff8] &&
    service e 0x15f38 none "_setjmp" && service e 0x15fd8 (some 0x14c40) "memset" &&
    service e 0x15ff0 (some 0x14c70) "__tls_get_addr" &&
    e.boundaries.length == 68 && e.branchTargets ==
      [0x7144,0x711c,0x7132,0x7163,0x716f,0x70d9,0x70d9,0x7130,0x7130] &&
    e.boundaries.any (fun b => b.addr == 0x70e3 && (b.edge matches .indirect 0x15f38)) &&
    e.boundaries.any (fun b => b.addr == 0x7163 && (b.edge matches .reference 0x1be8)) &&
    e.boundaries.any (fun b => b.addr == 0x716a && (b.edge matches .call 0x3ad0))

theorem reads :
    Bytes.u8 #[0x80] 0 = some 128 ∧ Bytes.u16 #[1,2] 0 = some 513 ∧
    Bytes.u32 #[1,2,3,4] 0 = some 0x04030201 ∧
    Bytes.u64 #[1,2,3,4,5,6,7,8] 0 = some 0x0807060504030201 ∧
    Bytes.cstring #[1,2,0,3] 1 3 = some [2] := by decide +kernel

theorem bounds :
    Bytes.u8 #[] 0 = none ∧ Bytes.u16 #[0] 0 = none ∧ Bytes.u32 #[1,2,3,4] 1 = none ∧
    Bytes.u64 #[1,2,3,4,5,6,7] 0 = none ∧ Bytes.slice #[1] 2 0 = none ∧
    Bytes.cstring #[65,0] 0 1 = none ∧ Bytes.cstring #[0] 0 2 = none ∧
    fits (2^64) (2^64-2) 2 = false ∧ displacement 1 0xfe 8 = none := by decide +kernel

-- Small reductions check the same predicates used by the full reader.
-- The compiled suite below exercises the whole image for every mutation.
def head : ElfHeader := ⟨64,5,0x4a8,14,13⟩
def text : Section := ⟨7,[116],1,6,0x1290,0x290,17,0,0,16,0⟩
def rx : Segment := ⟨1,5,0x290,0x1290,64,64,4096⟩
def rw : Segment := ⟨1,6,0x300,0x2300,0x138,0x138,4096⟩
def got : Section := ⟨9,[103],1,3,0x2300,0x300,48,0,0,8,0⟩
def layout : Layout := ⟨head,0,[rx,rw],[text,got]⟩
def fn : Symbol := ⟨3,[102],1,2,3,7,0x1290,17,none⟩

theorem controls :
    (ElfHeader.profile header.toArray).isSome = true ∧ head.valid 2088 = true ∧
    text.valid head 2088 = true ∧ rx.valid 2088 0 = true ∧ rx.separated rw = true ∧
    layout.fileOffset 0x1290 17 = some 0x290 ∧
    (selectExport [fn] [102]).isSome = true ∧ fn.inText text = true ∧
    (layout.resolve #[] [fn] false 0 0x2318 1 3 0).isSome = true ∧
    (Boundary.walk #[0x66,0xb8,1,0,0x66,0x0f,0xef,0xc0,0x66,0x90,0xfe,0xc0,0xfe,0xc8]
      0x1290 0 [] 14).map (List.map Boundary.length) = some [4,4,2,2,2] ∧
    (Boundary.walk body.toArray 0x1290 0 [] 17).isSome = true := by decide +kernel

theorem relr :
    ([0x1000,11,3].foldlM unpackRelr (none,[])) =
      some (some 0x13f8,[0x1200,0x1018,0x1008,0x1000]) ∧
    (unpackRelr (none,[]) 3).isNone = true ∧
    (unpackRelr (some (2^64-8),[]) 3).isNone = true := by decide +kernel

end Checks.X64Elf
