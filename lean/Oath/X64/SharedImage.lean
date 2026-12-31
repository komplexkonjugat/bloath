import Oath.X64.SharedDecode

namespace Oath.X64.Structural.DSO
set_option backward.match.sparseCases false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def executable (code : Octets) : Span := ⟨text,(stubs ++ pad bodySize code 0xcc).toArray⟩
def constants (pool : Octets) : Span := ⟨ro,(pad poolSize pool).toArray⟩

def mainWalk : List Boundary :=
  [⟨entryPC,4,.other⟩,⟨entryPC+4,1,.other⟩,⟨entryPC+5,5,.call tlsPC⟩,⟨entryPC+10,1,.other⟩,
   ⟨entryPC+11,5,.other⟩,⟨entryPC+16,2,.branch (entryPC+28)⟩,
   ⟨entryPC+18,2,.other⟩,⟨entryPC+20,3,.other⟩,⟨entryPC+23,4,.other⟩,
   ⟨entryPC+27,1,.other⟩,⟨entryPC+28,4,.other⟩]
def lastWalk : List Boundary :=
  [⟨lastPC,4,.other⟩,⟨lastPC+4,1,.other⟩,⟨lastPC+5,5,.call tlsPC⟩,⟨lastPC+10,1,.other⟩,
   ⟨lastPC+11,3,.other⟩,⟨lastPC+14,1,.other⟩]

def image (code pool : Octets) (sym : Symbol) (body : Octets) (bs : List Boundary) : ElfImage :=
  ⟨file,text,tags,syms,relocs,[executable code],[constants pool],sym,body.toArray,bs⟩

theorem walks :
    Boundary.walk wrapper.toArray entryPC 0 [] 32 = some mainWalk ∧
    Boundary.walk lastCode.toArray lastPC 0 [] 15 = some lastWalk ∧
    entryPC+wrapper.length = bodyPC := by decide +kernel

variable {code pool : Octets} (hc : code.length ≤ bodySize) (hp : pool.length ≤ poolSize)
include hc hp

theorem read_spans :
    file.spans (serialize code pool) true = some [executable code] ∧
    file.spans (serialize code pool) false = some [constants pool] := by
  obtain ⟨rx,r,_⟩ := spans hc hp
  have codeEq : (serialize code pool).slice 0x1000 0x4000 = some (executable code).bytes := by
    rw [Bytes.slice,capacity hc hp]
    exact congrArg some (Array.toList_inj.mp rx)
  have poolEq : (serialize code pool).slice 0x5000 0x1000 = some (constants pool).bytes := by
    rw [Bytes.slice,capacity hc hp]
    exact congrArg some (Array.toList_inj.mp r)
  constructor
  · change [text].mapM (file.span (serialize code pool) true) = _
    have span : file.span (serialize code pool) true text = some (executable code) := by
      change ((serialize code pool).slice 0x1000 0x4000).map (Span.mk text) = _
      rw [codeEq]; rfl
    rw [List.mapM_cons,span]; rfl
  · change [ro].mapM (file.span (serialize code pool) false) = _
    have span : file.span (serialize code pool) false ro = some (constants pool) := by
      change ((serialize code pool).slice 0x5000 0x1000).map (Span.mk ro) = _
      rw [poolEq]; rfl
    rw [List.mapM_cons,span]; rfl

private theorem decode (sym : Symbol) (off : Nat) (body : Octets) (bs : List Boundary)
    (select : selectExport syms sym.name = some sym)
    (atOff : file.fileOffset sym.value sym.size = some off)
    (bytes : (serialize code pool).slice off sym.size = some body.toArray)
    (walk : Boundary.walk body.toArray sym.value 0 [] body.length = some bs)
    (valid : bs.all (Boundary.valid file text sym relocs bs) = true) :
    decodeElf (serialize code pool) sym.name = some (image code pool sym body bs) := by
  obtain ⟨rx,r⟩ := read_spans hc hp
  unfold decodeElf
  refine Option.bind_eq_some_iff.mpr ⟨_,read_layout hc hp,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨text,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨str,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨dyn,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,read_tags hc hp,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,read_symbols hc hp,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,read_relocations hc hp,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,select,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,atOff,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,bytes,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,walk,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,rx,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,r,?_⟩
  have exports : (syms.filter Symbol.exported).all (Symbol.inText text) = true := by decide +kernel
  exact Option.guard_eq_some_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨exports,valid⟩⟩

theorem roundtrip :
    decodeElf (serialize code pool) name = some (image code pool entry wrapper mainWalk) ∧
    decodeElf (serialize code pool) lastName = some (image code pool last lastCode lastWalk) := by
  obtain ⟨x,y⟩ := entries hc hp
  exact ⟨decode hc hp entry 0x1fe0 wrapper mainWalk rfl rfl x walks.1 rfl,
    decode hc hp last 0x10a0 lastCode lastWalk rfl rfl y walks.2.1 rfl⟩

theorem immutable :
    let a := serialize code pool
    let e := image code pool entry wrapper mainWalk
    Decoded a name 0 e ∧ e.exports = [entry,last] ∧ e.relocations = relocs ∧
      e.executable = [executable code] ∧ e.constants = [constants pool] ∧
      (∀ s ∈ e.executable, s.source.write = false ∧ s.source.exec = true ∧
        s.bytes = a.extract s.source.offset (s.source.offset+s.source.size)) ∧
      (∀ s ∈ e.constants, s.source.write = false ∧ s.source.exec = false ∧
        s.bytes = a.extract s.source.offset (s.source.offset+s.source.size)) ∧
      (∀ p ∈ e.layout.loads, p.flags = 4 ∨ p.flags = 5 ∨ p.flags = 6) := by
  have d := decodeElf_sound (roundtrip hc hp).1
  refine ⟨d,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · intro s mem
    obtain ⟨_,w,x,_,_,_,_,bytes,_⟩ := Layout.spans_sound d.executable mem
    exact ⟨w,x,bytes⟩
  · intro s mem
    obtain ⟨_,w,x,_,_,_,_,bytes,_⟩ := Layout.spans_sound d.constants mem
    exact ⟨w,x,bytes⟩
  · intro p mem
    have ok := (Layout.read_sound d.file).2.2.2.2.1
    exact ((Layout.loads_sound ok).1 p mem).2.2.2.2

end Oath.X64.Structural.DSO
