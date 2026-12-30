import Oath.X64.LLVM.Calls.Source

/- The base decoder wins unconditionally, including its scalar double
   minimum and maximum path. Extra forms are decoded only on fetch misses.
   The same 15-byte executable window drives validation and replay. -/
namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic (FP)
open Oath.X64.LLVM.Target (Image)
open Structural.Numeric (Special)
set_option backward.match.sparseCases false

inductive Extra where
  | unary (f : FP) (k : Nat)
  | duplicate (d width : Nat) (src : Address)
  | insert (d a : Nat) (src : Address) (lane : Nat)
  | odd (d a : Nat)
  | shuffle (d a : Nat)
  | extreme (d width a b : Nat) (maximum : Bool)
  | arithmetic (tag d width a b : Nat)

def extra (f : Fields) : Option Extra := do
  let h := f.head
  guard (h.clean && h.vex)
  let d := f.regIndex
  let b := f.modRM.lo + 8*h.b
  let reg := f.modRM.hi == 3
  match h.table,h.pp,h.op with
  | 1,3,0x12 =>
    guard (!reg && !h.long && h.v == 0)
    return .duplicate d 128 f.address
  | 2,1,0x19 =>
    guard (!reg && h.long && !h.w && h.v == 0)
    return .duplicate d 256 f.address
  | 3,1,0x21 =>
    guard (!reg && !h.long && f.imm%16 == 0 && f.imm < 64)
    return .insert d h.v f.address (f.imm/16)
  | 1,2,0x16 =>
    guard (reg && !h.long && h.v == 0)
    return .odd d b
  | 1,1,0xc6 =>
    guard (reg && !h.long && h.v == b && f.imm == 1)
    return .shuffle d b
  | 1,1,0x5d | 1,1,0x5f =>
    guard reg
    return .extreme d h.vectorWidth h.v b (h.op == 0x5f)
  | 1,1,0x58 | 1,1,0x59 | 1,1,0x5c | 1,1,0x5e =>
    guard reg
    let tag := match h.op with
      | 0x58 => 16
      | 0x59 => 18
      | 0x5c => 17
      | _ => 19
    return .arithmetic tag d h.vectorWidth h.v b
  | _,_,_ =>
    match ← Structural.Numeric.special f with
    | .sqrt t => return .unary t 0
    | .floor t => return .unary t 2
    | .ceil t => return .unary t 3
    | .trunc t => return .unary t 4
    | .extremum .. => none

def Extra.exec (m : Machine) : Extra → Effect Plan
  | .unary f tag => .ok (.produce (Structural.Numeric.unary m f tag))
  | .duplicate d w src => do
    let v ← m.read (.mem src 64)
    let z := Lane.pack 64 (fun _ => ⟨v,0⟩) (w/64)
    return .exact (m.put (← State.index d) true w z.value)
  | .insert d a src i => do
    let x ← m.read (.vec a 128)
    let v ← m.read (.mem src 32)
    let z := Lane.pack 32 (fun j => ⟨if j = i then v else laneBits 32 x j,0⟩) 4
    return .exact (m.put (← State.index d) true 128 z.value)
  | .odd d a => do
    let x ← m.read (.vec a 128)
    let z := Lane.pack 32 (fun j => ⟨laneBits 32 x (j/2*2+1),0⟩) 4
    return .exact (m.put (← State.index d) true 128 z.value)
  | .shuffle d a => do
    let x ← m.read (.vec a 128)
    let z := Lane.pack 64 (fun j => ⟨laneBits 64 x (1-j),0⟩) 2
    return .exact (m.put (← State.index d) true 128 z.value)
  | .extreme d w a b maximum => do
    let x ← m.read (.vec a w)
    let y ← m.read (.vec b w)
    let z := Lane.pack 64 (fun i => SSE.minmax .f64 maximum (laneBits 64 x i) (laneBits 64 y i)) (w/64)
    return .exact (← (m.raise z.status).write true (.vec d w) z.value)
  | .arithmetic k d w a b => do
    let x ← m.read (.vec a w)
    let y ← m.read (.vec b w)
    let z := Lane.pack 64 (fun i => SSE.arithmetic .f64 k (laneBits 64 x i) (laneBits 64 y i)) (w/64)
    return .produce ⟨m.raise z.status,← State.index d,true,w,.f64,false,0,z.value⟩

inductive Decoded
  | base (i : Inst)
  | double (f : Fields)
  | more (n : Nat) (op : Extra)

def Decoded.length : Decoded → Nat
  | .base i => i.length
  | .double f => (Fields.codec.write f).length
  | .more n _ => n

def Decoded.edge (pc : Nat) : Decoded → Option Edge
  | .base i => i.edge pc
  | _ => some .other

def parse (xs : Octets) : Option Decoded := do
  if let some i := decode xs then return .base i
  if let some f := Machine.readSD xs then return .double f
  let (f,_) ← Fields.codec.read xs
  let n := (Fields.codec.write f).length
  guard (1 ≤ n ∧ n ≤ 15)
  return .more n (← extra f)

def advance (m : Machine) (pc : Nat) : Machine := {m with core := {m.core with pc}}

def Decoded.exec (m : Machine) : Decoded → Effect Plan
  | .base i => m.exec i
  | .double f => m.execSD f
  | .more n op =>
    if m.core.pc+n < 2^64 then op.exec (advance m (m.core.pc+n)) else .error .address

def issueCPU (m : Machine) : Effect Plan :=
  if MXCSR.valid m.mxcsr then
    match parse (m.core.mem.window m.core.pc 15) with
    | some i => i.exec m
    | none => .error .fetch
  else .error .unsupported

def Raw (m t : Machine) := ∃ p, issueCPU m = .ok p ∧ p.Next t

theorem unchanged {m : Machine} (ok : m.issue = .ok p) : issueCPU m = .ok p := by
  unfold Machine.issue ByteMap.fetch at ok
  split at ok <;> try contradiction
  rename_i valid
  rw [issueCPU,ite_eq_left valid,parse]
  split at ok
  · next i h => rw [h]; exact ok
  · next h =>
    split at ok <;> try contradiction
    rename_i f read
    rw [h,read]
    exact ok

theorem original {m t : Machine} (ok : m.issue = .ok p) : Raw m t ↔ m.Step t := by
  constructor
  · rintro ⟨_,h,next⟩
    cases Except.ok.inj ((unchanged ok).symm.trans h)
    exact ⟨_,ok,next⟩
  · rintro ⟨_,h,next⟩
    exact ⟨_,unchanged h,next⟩

def scan (pc : Nat) (xs : Octets) : Nat → Option (List X64.Boundary)
  | 0 => if xs.isEmpty then some [] else none
  | fuel+1 => do
    if xs.isEmpty then return []
    let i ← parse (xs.take 15)
    guard (0 < i.length ∧ i.length ≤ xs.length)
    return ⟨pc,i.length,← i.edge pc⟩::(← scan (pc+i.length) (xs.drop i.length) fuel)

def image (a : Bytes) (requested : Octets) : Option Image := do
  let l ← Layout.read a 0
  let text ← l.named ".text"
  let str ← l.named ".dynstr"
  let dyn ← l.named ".dynamic"
  let ds ← l.dynamic a str dyn
  let syms ← l.symbols a ds text str
  let rs ← l.relocations a ds syms
  let entry ← selectExport syms requested
  let off ← l.fileOffset entry.value entry.size
  let body ← a.slice off entry.size
  let bs ← scan entry.value body.toList body.size
  let code ← l.spans a true
  let data ← l.spans a false
  let obj : ElfImage := ⟨l,text,ds,syms,rs,code,data,entry,body,bs⟩
  let e : Image := ⟨a,obj,[]⟩
  let _ ← e.getter
  Option.guard (fun _ => obj.exports.all (Symbol.inText text) &&
    obj.exports.all (Target.separate entry) && bs.all (X64.Boundary.valid l text entry rs bs)) e

structure Bound (a : Bytes) (name : Octets) (e : Image) : Prop where
  bytes : e.bytes = a
  file : Layout.read a 0 = some e.elf.layout
  text : e.elf.layout.named ".text" = some e.elf.text
  symbols : ∃ str dyn, e.elf.layout.named ".dynstr" = some str ∧ e.elf.layout.named ".dynamic" = some dyn ∧
    e.elf.layout.dynamic a str dyn = some e.elf.dynamic ∧
    e.elf.layout.symbols a e.elf.dynamic e.elf.text str = some e.elf.symbols
  relocations : e.elf.layout.relocations a e.elf.dynamic e.elf.symbols = some e.elf.relocations
  executable : e.elf.layout.spans a true = some e.elf.executable
  constants : e.elf.layout.spans a false = some e.elf.constants
  entry : selectExport e.elf.symbols name = some e.elf.entry
  exports : ∀ y ∈ e.elf.exports, y.inText e.elf.text = true
  isolated : ∀ y ∈ e.elf.exports, Target.separate e.elf.entry y = true
  body : ∃ off, e.elf.layout.fileOffset e.elf.entry.value e.elf.entry.size = some off ∧
    a.slice off e.elf.entry.size = some e.elf.body
  walk : scan e.elf.entry.value e.elf.body.toList e.elf.body.size = some e.elf.boundaries
  boundaries : ∀ b ∈ e.elf.boundaries,
    b.valid e.elf.layout e.elf.text e.elf.entry e.elf.relocations e.elf.boundaries = true
  getter : e.getter = some ()

theorem image_ok (ok : image a name = some e) : Bound a name e := by
  simp only [image,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,Bool.and_eq_true] at ok
  obtain ⟨_,file,_,text,str,hs,dyn,hd,_,ds,_,syms,_,rs,_,entry,off,atOff,_,body,
    _,walk,_,code,_,data,⟨⟩,getter,rfl,⟨exp,sep⟩,valid⟩ := ok
  exact ⟨rfl,file,text,⟨str,dyn,hs,hd,ds,syms⟩,rs,code,data,entry,List.all_eq_true.mp exp,
    List.all_eq_true.mp sep,⟨off,atOff,body⟩,walk,List.all_eq_true.mp valid,getter⟩

def hint (e : Image) : Hint :=
  ⟨e.elf.entry.name,e.elf.entry.value,e.elf.executable.map fun s => (s.source.addr,s.bytes.toList)⟩

def regenerate (a : Bytes) (name : Octets) := hint <$> image a name

def window (e : Image) (pc : Nat) : Option Octets := do
  guard (e.elf.text.covers pc 15)
  return (← e.atVA pc 15).toList

def constant (e : Image) (pc n : Nat) : Option Nat := do
  guard (n = 4 ∨ n = 8)
  guard (e.elf.constants.any fun s => s.source.covers pc n)
  return Bytes.little (← e.atVA pc n)

open Arch (World)
open Loops (Safe Outside)

structure Loaded (b : World) : Prop where
  code : ∀ pc xs, window b.image pc = some xs →
    b.start.core.mem.window pc 15 = xs ∧ ∀ i, i < 15 → Outside b (-4096) (pc+i)
  data : ∀ pc n x, constant b.image pc n = some x →
    b.start.core.mem.load pc n = some x ∧ ∀ i, i < n → Outside b (-4096) (pc+i)

theorem sameWindow {m u : ByteMap}
    (eq : ∀ i, i < n → u.cell (p+i) = m.cell (p+i)) : u.window p n = m.window p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have tail (i) (lt : i < n) : u.cell (p+1+i) = m.cell (p+1+i) := by
      rw [Nat.add_right_comm,Nat.add_assoc]; exact eq _ (Nat.succ_lt_succ lt)
    have hd : u.fetchByte p = m.fetchByte p := by
      unfold ByteMap.fetchByte
      rw [show u.cell p = m.cell p from eq 0 (Nat.zero_lt_succ _)]
    rw [ByteMap.window,ByteMap.window,hd,ih tail]

theorem Loaded.window_eq {b : World} (loaded : Loaded b) (safe : Safe b (-4096) m)
    (ok : window b.image pc = some xs) : m.window pc 15 = xs := by
  obtain ⟨hit,code⟩ := loaded.code _ _ ok
  exact (sameWindow (fun i lt => safe.caller _ (code i lt))).trans hit

theorem Loaded.constant_eq {b : World} (loaded : Loaded b) (safe : Safe b (-4096) m)
    (ok : constant b.image pc n = some x) : m.load pc n = some x := by
  obtain ⟨hit,data⟩ := loaded.data _ _ _ ok
  exact (Arch.same_load (fun i lt => safe.caller _ (data i lt))).trans hit

end Oath.X64.LLVM.Calls
