import Oath.X64.HeapCert
import Oath.X64.NumericCert

/- A single selected Linux entry per DSO. Link-time addresses are fixed;
   the loader adds one common bias. The name of the BIR definition is
   kept in its Release.Export. The C ABI uses the stable name blood_entry.
   The dynamic loader only writes the GOT, never instructions or literals. -/
namespace Oath.X64.Structural.DSO
set_option backward.match.sparseCases false

def name := ascii "blood_entry"
def lastName := ascii "blood_last_trap_code"
def entryPC := 0x2fe0
def bodyPC := 0x3000
def poolPC := 0x6000
def bodySize := poolPC-bodyPC
def poolSize := 4096
def imports : Heap.Imports := ⟨0x2000,0x2020,0x2060,poolPC⟩
def tlsPC := 0x2080
def lastPC := 0x20a0
def got := 0x1800
def slots (base : Nat) : TrapSlots := ⟨⟨base,24⟩,8,4,0⟩

def w (x : Nat) := Codec.emit x 2
def d (x : Nat) := Codec.emit x 4
def q (x : Nat) := Codec.emit x 8
def zero (n : Nat) : Octets := List.replicate n 0
def pad (n : Nat) (xs : Octets) (b : UInt8 := 0) := xs ++ List.replicate (n-xs.length) b
def rel (after target : Nat) := d (2^32+target-after)

-- Internal service ABI: (old, oldBytes, newBytes) in RDI, RSI, RDX.
-- Save the static chain around all foreign calls. Growth allocates
-- first and releases the old allocation only after a successful copy.
def allocate : Octets :=
  [0x41,0x52, 0x48,0x89,0xd6, 0xbf,1,0,0,0, 0xff,0x15] ++ rel 0x2010 got ++
  [0x41,0x5a,0xc3]

def grow : Octets :=
  [0x41,0x52,0x53,0x55, 0x48,0x89,0xfb, 0x48,0x89,0xf5, 0xe8] ++ rel 0x202f imports.alloc ++
  [0x48,0x85,0xc0, 0x74,29, 0x48,0x89,0xc7, 0x48,0x89,0xde, 0x48,0x89,0xea,
    0xff,0x15] ++ rel 0x2043 (got+8) ++
  [0x48,0x89,0xc5, 0x48,0x89,0xdf, 0xe8] ++ rel 0x204e imports.free ++
  [0x48,0x89,0xe8, 0x5d,0x5b,0x41,0x5a,0xc3]

def release : Octets :=
  [0x41,0x52,0xff,0x15] ++ rel 0x2068 (got+16) ++ [0x31,0xc0,0x41,0x5a,0xc3]

-- Initial-exec TLS. The TPOFF64 word is relative to the calling
-- thread's FS base, not the DSO's load bias. Slot 16 is private.
def resolver : Octets :=
  [0x4c,0x8b,0x15] ++ rel 0x2087 (got+24) ++
  [0x64,0x4c,0x03,0x14,0x25,0,0,0,0, 0x4c,0x8b,0x1d] ++ rel 0x2097 (got+32) ++
  [0x4d,0x89,0x5a,0x10,0xc3]

def enter (pc : Nat) : Octets :=
  [0xf3,0x0f,0x1e,0xfa, 0x50,0xe8] ++ rel (pc+10) tlsPC ++ [0x58]

def lastCode := enter lastPC ++ [0x41,0x8b,0x02,0xc3]

-- Tail entry leaves stack arguments in place. The active-unwind path
-- cannot clear the pending code. On an idle thread the structural
-- prologue probes the frame and clears the code before any BIR guard.
def wrapper := enter entryPC ++
  [0x41,0x80,0x7a,4,0, 0x74,10, 0x31,0xc0, 0x41,0x8b,0x12, 0x66,0x0f,0xef,0xc0,0xc3,
    0x0f,0x1f,0x40,0]

def services : Octets :=
  pad 32 allocate 0xcc ++ pad 64 grow 0xcc ++ pad 32 release 0xcc ++
  pad 32 resolver 0xcc

def stubs := services ++ pad (entryPC-lastPC) lastCode 0xcc ++ wrapper

def strings (xs : List String) : Octets := 0 :: xs.flatMap (fun x => ascii x ++ [0])
def index (xs : List String) (s : String) := (strings (xs.takeWhile fun x => decide (x ≠ s))).length
def sections := [".dynsym",".dynstr",".gnu.hash",".rela.dyn",".text",".rodata",
  ".got",".tdata",".dynamic",".shstrtab"]
def names := ["calloc","memcpy","free","blood_entry","blood_last_trap_code",
  "__blood_in_trap","libc.so.6"]

def header := [q 0x00010102464c457f, q 0, w 3, w 62, d 1, q 0, q 64,
  q 0x480, d 0, w 64, w 56, w 8, w 64, w 11, w 10].flatten

def ph (kind flags off va len align : Nat) :=
  [d kind,d flags,q off,q va,q va,q len,q len,q align].flatten

def dynamic := [1,index names "libc.so.6", 6,0x200, 11,24, 5,0x2b0, 10,(strings names).length,
  7,0x350, 8,120, 9,24, 0x6ffffef5,0x320, 30,24, 0,0].flatMap q

def programs := [ph 1 4 0 0 0x800 4096, ph 1 6 0x800 got 0x800 4096,
  ph 1 5 0x1000 0x2000 0x4000 4096, ph 1 4 0x5000 poolPC poolSize 4096,
  ph 2 6 0x840 0x1840 dynamic.length 8, ph 7 4 0x828 0x1828 24 8,
  ph 0x6474e552 4 0x800 got 0x800 1, ph 0x6474e551 6 0 0 0 16]

def sh (s : String) (kind flags va off len link info align stride : Nat) :=
  [d (index sections s), d kind, q flags, q va, q off, q len,
    d link, d info, q align, q stride].flatten

def tableBytes := [zero 64, sh ".dynsym" 11 2 0x200 0x200 168 2 1 8 24,
  sh ".dynstr" 3 2 0x2b0 0x2b0 (strings names).length 0 0 1 0,
  sh ".gnu.hash" 0x6ffffff6 2 0x320 0x320 40 1 0 8 0,
  sh ".rela.dyn" 4 2 0x350 0x350 120 1 0 8 24,
  sh ".text" 1 6 0x2000 0x1000 0x4000 0 0 16 0,
  sh ".rodata" 1 2 poolPC 0x5000 poolSize 0 0 16 0,
  sh ".got" 1 3 got 0x800 40 0 0 8 8, sh ".tdata" 1 0x403 0x1828 0x828 24 0 0 8 0,
  sh ".dynamic" 6 3 0x1840 0x840 dynamic.length 2 0 8 16,
  sh ".shstrtab" 3 0 0 0x400 (strings sections).length 0 0 1 0]

def symbol (s : String) (vis kind sec pc size : Nat) :=
  d (index names s) ++ [UInt8.ofNat (16+kind),vis.toUInt8] ++ w sec ++ q pc ++ q size

def symbols := [zero 24] ++ (names.take 3).map (fun s => symbol s 0 2 0 0 0) ++
  [symbol "blood_entry" 3 2 5 entryPC wrapper.length,
   symbol "blood_last_trap_code" 3 2 5 lastPC lastCode.length,
   symbol "__blood_in_trap" 3 6 8 4 1]

def hash (s : String) := (ascii s).foldl (fun h c => (33*h + c.toNat) % 2^32) 5381

def gnuHash :=
  let hs := ((names.drop 3).take 3).map hash
  let mark := fun b i => if bitSet b i then b else b + 2^i
  let bloom := hs.foldl (fun b h => mark (mark b (h%64)) (h/32%64)) 0
  d 1 ++ d 4 ++ d 1 ++ d 5 ++ q bloom ++ d 4 ++
    hs.zipIdx.flatMap (fun (h,i) => d (h/2*2+(i == 2).toNat))

def rela (off kind sym add : Nat) := q (got+off) ++ d kind ++ d sym ++ q add
def relocations := rela 0 6 1 0 ++ rela 8 6 2 0 ++ rela 16 6 3 0 ++
  rela 24 18 0 0 ++ rela 32 8 0 poolPC

def blocks :=
  [header] ++ programs ++ symbols ++ [zero 8, pad 0x70 (strings names),
    pad 0x30 gnuHash, pad 0xb0 relocations, pad 0x80 (strings sections)] ++
    tableBytes ++ [zero 256, dynamic, zero (0x7c0-dynamic.length)]

def metadata := blocks.flatten

def serialize (code pool : Octets) : Bytes :=
  (metadata ++ stubs ++ pad bodySize code 0xcc ++ pad poolSize pool).toArray

end Oath.X64.Structural.DSO
