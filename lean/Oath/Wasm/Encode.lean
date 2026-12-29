import Oath.Wasm.Trap

/- Binary encoding for the structural backend. Refuse an instruction
   outside this vocabulary. The decoder independently checks field widths,
   section lengths, control boundaries, indices and the full type stack. -/
namespace Oath.Wasm.Structural
set_option backward.match.sparseCases false

def uleb : Nat → Nat → Bytes
  | 0,_ => []
  | k+1,n => if n < 128 then [n] else (128+n%128)::uleb k (n/128)

def sleb : Nat → Int → Bytes
  | 0,_ => []
  | k+1,n => if -64 ≤ n && n < 64 then [(n%128).toNat]
    else (128+(n%128).toNat)::sleb k (n/128)

def lengthen (xs : Bytes) := uleb 5 xs.length ++ xs

def sectionBytes (id : Nat) (bs : Bytes) := id::lengthen bs

def vecBytes (write : α → Bytes) (xs : List α) := uleb 5 xs.length ++ xs.flatMap write

def valByte : Val → Nat
  | .i32 => 0x7f | .i64 => 0x7e | .f32 => 0x7d | .f64 => 0x7c
  | .v128 => 0x7b | .funcRef => 0x70 | .externRef => 0x6f

def opBytes : Instr → Option Bytes
  | .unreachable => some [0]
  | .nop => some [1]
  | .loop .empty => some [3,0x40]
  | .branchIf .empty => some [4,0x40]
  | .finish => some [0x0b]
  | .br i => some (0x0c::uleb 5 i)
  | .ret => some [0x0f]
  | .call i => some (0x10::uleb 5 i)
  | .select none => some [0x1b]
  | .localGet i => some (0x20::uleb 5 i)
  | .localSet i => some (0x21::uleb 5 i)
  | .access k a => some (k::uleb 5 a.align ++ uleb 5 a.offset)
  | .int32 n => some (0x41::sleb 5 n)
  | .int64 n => some (0x42::sleb 10 n)
  | .numeric k => some [k]
  | _ => none

def bodyBytes (b : Body) : Option Bytes := do
  let locals := vecBytes (fun (n,t) => uleb 5 n ++ [valByte t]) b.locals
  return lengthen (locals ++ (← b.ops.mapM opBytes).flatten)

def signatureBytes (s : Signature) : Bytes :=
  0x60::lengthen (s.params.map valByte) ++ lengthen (s.results.map valByte)

def exportBytes (e : Export) := lengthen e.name ++ [e.kind.ctorIdx] ++ uleb 5 e.index

def encode (m : Module) : Option Bytes := do
  let bodies ← m.code.mapM bodyBytes
  return magic ++ sectionBytes 1 (vecBytes signatureBytes m.types) ++
    sectionBytes 3 (vecBytes (uleb 5) m.functions) ++ sectionBytes 5 [1,1,1,1] ++
    sectionBytes 7 (vecBytes exportBytes m.exports) ++ sectionBytes 10 (vecBytes id bodies)

deriving instance DecidableEq for ImportKind, Import, Export, Mode, Element, Data, Module

def serialize (m : Module) : Option Bytes := do
  let input ← encode m
  guard (validate input = some m)
  return input

theorem roundtrip {m : Module} {input : Bytes} (h : serialize m = some input) :
    encode m = some input ∧ decode input = some m ∧ m.validated = true := by
  obtain ⟨bs,enc,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,checked,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  unfold guard at checked
  split at checked
  · next valid => exact ⟨enc,Option.filter_eq_some_iff.mp valid⟩
  · contradiction

end Oath.Wasm.Structural
