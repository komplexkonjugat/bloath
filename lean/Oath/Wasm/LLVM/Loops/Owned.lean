import Oath.Wasm.LLVM.Loops.Bytes

/- The array is a logical vector of bytes on the BIR side. A cut
   relates each byte to a live Wasm load. Probe addresses are loop
   invariant, but the result of reading a probe is version dependent. -/
namespace Oath.Wasm.LLVM.Loops
open Structural.Linear (Patch Cells)
open BIR.Generic (bits bits_range)
set_option backward.match.sparseCases false

structure Owned where
  len : Nat
  probe : Nat
  iv : Nat
  array : Nat
  targetIV : Nat
  targetBase : Nat
  targetAddr : Nat
  global : Nat
  bottom : Nat
  reserve : Nat
  pad : Nat
  size : Nat
  byte : Nat
  k : Nat
  stride : Nat
  origin : BIR.Origin

namespace Owned
def count := var32 0
def pos := var32 1
def index := var32 2
def watch := E.param 8 3
def row := var32 4
def col := E.param 8 5
def bit := E.param 8 6
def old := E.param 8 7
def new := E.param 8 8
def out := E.param 8 9
def j := inc index
def wide := E.make (.bor 32) old bit
def byteOr := E.make (.bor 8) old bit

variable (a : Owned)
def capacity := 2^a.k*a.size
def area : Area := ⟨a.bottom+a.pad,a.size,some (a.global,a.bottom)⟩
def base := E.num a.area.base
def addr := add a.base pos
def dest := if a.k = 0 then index else row
def columnExpr := E.make (.band 32) index (.num (2^a.k-1))
def updated := if a.k = 0 then new else byteOr
def operand := if a.k = 0 then index else byteOr
def reserved (p : Image) := a.area.onTrap p.inst.globals
def soundShape (k : Graph) :=
  a.k ≤ 3 ∧ a.byte < 256 ∧ 0 < a.size ∧ a.pad+a.size ≤ a.reserve ∧
  a.bottom+a.reserve < 2^32 ∧ a.bottom+a.reserve ≤ k.p.mem.size ∧
  a.capacity < 2^32 ∧ equalityLatch a.stride ∧
  k.spec.base+16 ≤ k.p.mem.size ∧ a.origin.getD 0xffffffff < 2^32 ∧
  k.spec.physical < 2^32 ∧ a.bottom+a.reserve ≤ k.spec.base
instance (k : Graph) : Decidable (a.soundShape k) := by unfold soundShape; infer_instance

def inputs (p : Image) : Ports :=
  ⟨[(a.len,.scalar count),(a.probe,.scalar pos)],[(0,count),(1,pos)],p.inst.globals,0⟩

def ports (p : Image) (i : E) (v : Nat) : Ports :=
  ⟨(a.iv,.scalar i)::(a.array,.array a.size v)::(a.inputs p).slots,
    [(a.targetIV,i),(a.targetBase,.num a.bottom),(a.targetAddr,a.addr),(0,count)],a.reserved p,v⟩

def pre (good : Bool) : Laws :=
  [.test (lt (.num a.capacity) count) (!good),
   .test (eqz (lt (.num a.capacity) count)) good]

def atIndex (good : Bool) : Laws :=
  [.test (lt pos (.num a.size)) good,.test (lt (.num (a.size-1)) pos) (!good)]

def denied (p : Image) (spec : Spec) (good : Bool) : Case :=
  ⟨a.pre good ++ (if good then a.atIndex false else []) ++ recordLaws spec a.origin,
    .fault 4 a.origin 4 (a.reserved p)⟩

def peek (v : Nat) (x : E) : Laws :=
  [.read (.array a.size v) pos x,.load v 1 a.addr x]

def beginAt (p : Image) (active : Bool) : Case :=
  ⟨a.pre true ++ a.atIndex true ++
    [.test (lt (.num 0) count) active,.test (eqz count) (!active),
     .init a.size (.num a.byte) 1,.fill 0 a.base (.num a.byte) (.num a.size) 1] ++
    a.peek 1 (.num a.byte),
    if active then .next (a.ports p (.num 0) 1) else .ret (.num a.byte) 1⟩

def readTest (done : Bool) : Laws :=
  a.peek 0 watch ++
    [.test (lt index count) true,.test (lt (.num 0) watch) done,.test watch done]

def packed : Laws :=
  [.arith ⟨64,false⟩ .div index (.num (2^a.k)) row,
   .arith ⟨64,false⟩ .rem index (.num (2^a.k)) col,
   .arith ⟨8,false⟩ .shl (.num 1) col bit,
   .read (.array a.size 0) row old,
   .numeric 0x76 index (.num a.k) row,
   .load 0 1 (add a.base row) old,
   .same a.columnExpr col,.numeric 0x74 (.num 1) col bit,.same wide byteOr]

def writes : Laws :=
  (if a.k = 0 then [.narrow index 8 new] else a.packed) ++
    [.write a.size 0 a.dest a.updated 1,.store 0 1 (add a.base a.dest) a.operand 1,
     .arith u32 .add index (.num 1) j]

def turn (p : Image) (again : Bool) : Case :=
  ⟨a.readTest false ++ a.writes ++
    [.test (eqz (eq count j)) again,.test (lt j count) again] ++ a.peek 1 out,
    if again then .next (a.ports p j 1) else .ret out 1⟩

def book (p : Image) (spec : Spec) : Book :=
  ⟨a.inputs p,[a.beginAt p true,a.beginAt p false,a.denied p spec true,a.denied p spec false],
    a.ports p index 0,[a.turn p true,a.turn p false,⟨a.readTest true,.ret watch 0⟩]⟩

structure Args where
  mem : Memory
  n : Nat
  atIx : Nat
  len : n < 2^32
  raw : atIx < 2^32

def Args.input (v : Args) (p : Image) : Data :=
  ⟨[(a.len,.word v.n),(a.probe,.word v.atIx)],[(0,v.n),(1,v.atIx)],p.inst.globals,v.mem⟩

def Args.state (v : Args) (p : Image) (i : Nat) (mem : Memory) (f : Nat → Nat) : Data :=
  ⟨(a.iv,.word i)::(a.array,.owned 8 a.size f)::(v.input a p).slots,
    [(a.targetIV,i),(a.targetBase,a.bottom),(a.targetAddr,a.area.base+v.atIx),(0,v.n)],a.reserved p,mem⟩

def Args.inv (v : Args) (p : Image) (d : Data) :=
  ∃ i mem f, v.n ≤ a.capacity ∧ v.atIx < a.size ∧ i < v.n ∧
    Patch v.mem mem a.area.base a.size ∧ Cells mem a.area.base .byte a.size f ∧ d = v.state a p i mem f

def slot (i : Nat) := if a.k = 0 then i else i/2^a.k
def replacement (i : Nat) (f : Nat → Nat) :=
  if a.k = 0 then i%256 else bits (· || ·) 8 (f (i/2^a.k)) (2^(i%2^a.k))

def Args.model (v : Args) (i : Nat) (f g : Nat → Nat) (mem : Nat → Memory)
    (rest : Nat → Nat) : Model :=
  ⟨⟨(fun
    | 0 => v.n | 1 => v.atIx | 2 => i | 3 => f v.atIx
    | 4 => i/2^a.k | 5 => i%2^a.k | 6 => 2^(i%2^a.k)
    | 7 => f (i/2^a.k) | 8 => i%256 | _ => g v.atIx),rest⟩,
    [],(fun | 0 => f | _ => g),mem⟩

variable {a} {k : Graph}

theorem extent (ok : a.soundShape k) : a.area.base+a.size ≤ a.bottom+a.reserve := by
  change a.bottom+a.pad+a.size ≤ _
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ok.2.2.2.1 _

theorem fitsMemory (ok : a.soundShape k) {m : Memory} (fits : Fits k.p m) :
    a.area.base+a.size ≤ m.size := by
  unfold Memory.size
  rw [fits.1]
  exact Nat.le_trans (extent ok) ok.2.2.2.2.2.1

theorem bounds (ok : a.soundShape k) {i : Nat} (lt : i < a.size) :
    a.area.base+i < 2^32 ∧ a.size < 2^64 :=
  have stop := Nat.lt_of_le_of_lt (extent ok) ok.2.2.2.2.1
  ⟨Nat.lt_trans (Nat.add_lt_add_left lt _) stop,
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left ..) stop) (by decide)⟩

theorem addressEq (ok : a.soundShape k) {e : E} {r : Model} {i : Nat}
    (eq : e.eval r.env = i) (lt : i < a.size) :
    (add a.base e).eval r.env = a.area.base+i := by
  rw [add,E.make_eval,Op.eval,base,E.eval,eq,Nat.mod_eq_of_lt (bounds ok lt).1]

theorem access (ok : a.soundShape k) {r : Model} {e x : E} {i u : Nat}
    (live : Cells (r.mem u) a.area.base .byte a.size (r.array u))
    (idx : e.eval r.env = i) (lt : i < a.size) (data : x.eval r.env = r.array u i) :
    (Law.read (.array a.size u) e x).holds r ∧
      (Law.load u 1 (add a.base e) x).holds r := by
  have h : (r.mem u).load (a.area.base+1*i) 1 = some (r.array u i) := (live i lt).1
  rw [Nat.one_mul] at h
  rw [Law.holds,Law.holds,addressEq ok idx lt,idx,data]
  exact ⟨⟨lt,(bounds ok lt).2,rfl⟩,h⟩

theorem peek_valid (ok : a.soundShape k) {r : Model} {x : E} {i u : Nat}
    (live : Cells (r.mem u) a.area.base .byte a.size (r.array u))
    (idx : pos.eval r.env = i) (lt : i < a.size) (data : x.eval r.env = r.array u i) :
    Valid (a.peek u x) r :=
  let h := access ok live idx lt data
  cons.mpr ⟨h.1,cons.mpr ⟨h.2,empty _⟩⟩

theorem slot_lt {i : Nat} (h : i < a.capacity) : a.slot i < a.size := by
  unfold slot
  have lt := index_bound.mpr h
  split
  · next eq => rw [eq,Nat.pow_zero,Nat.div_one] at lt; exact lt
  · exact lt

theorem pack_valid (ok : a.soundShape k) {i : Nat} (raw : i < 2^32)
    (lt : i < a.capacity) (v : Args) {mem : Nat → Memory} {f g : Nat → Nat}
    (live : Cells (mem 0) a.area.base .byte a.size f) (rest : Nat → Nat) :
    let r := v.model a i f g mem rest
    Valid a.packed r ∧ row.eval r.env = i/2^a.k ∧
      byteOr.eval r.env = bits (· || ·) 8 (f (i/2^a.k)) (2^(i%2^a.k)) := by
  let r := v.model a i f g mem rest
  obtain ⟨small,div,rem⟩ := quotient (k := a.k) raw
  obtain ⟨narrow,tiny,mask,shift⟩ := column (i := i) ok.1
  have idx : index.eval r.env = i := Nat.mod_eq_of_lt raw
  have rowEq : row.eval r.env = i/2^a.k := Nat.mod_eq_of_lt small
  have colEq : col.eval r.env = i%2^a.k := Nat.mod_eq_of_lt (Nat.lt_trans narrow (by decide))
  have bitEq : bit.eval r.env = 2^(i%2^a.k) := Nat.mod_eq_of_lt tiny
  have hit : i/2^a.k < a.size := index_bound.mpr lt
  have bound : f (i/2^a.k) < 256 := (live _ hit).2
  have oldEq : old.eval r.env = f (i/2^a.k) := Nat.mod_eq_of_lt bound
  obtain ⟨read,load⟩ := access ok (r := r) (u := 0) (x := old) live rowEq hit oldEq
  have shiftWidth : a.k < 32 := Nat.lt_of_le_of_lt ok.1 (by decide)
  have countWidth : i%2^a.k < 32 := Nat.lt_trans narrow (by decide)
  have val : byteOr.eval r.env = bits (· || ·) 8 (f (i/2^a.k)) (2^(i%2^a.k)) := by
    rw [byteOr,E.make_eval,Op.eval,oldEq,bitEq]
  refine ⟨?_,rowEq,val⟩
  change Valid a.packed r
  refine cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨read,cons.mpr ⟨?_,
    cons.mpr ⟨load,cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨?_,empty _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · rw [Law.holds,idx,rowEq,E.eval]; exact div
  · rw [Law.holds,idx,colEq,E.eval]; exact rem
  · rw [Law.holds,colEq,bitEq,E.eval]; exact shift
  · rw [Law.holds,idx,rowEq,E.eval]
    refine ⟨i/2^(a.k%32),rfl,?_⟩
    rw [Nat.mod_eq_of_lt shiftWidth]
  · rw [Law.holds,columnExpr,E.make_eval,Op.eval,E.eval,idx,colEq,mask]
  · rw [Law.holds,E.eval,colEq,bitEq]
    refine ⟨1*2^(i%2^a.k%32),rfl,?_⟩
    rw [Nat.one_mul,Nat.mod_eq_of_lt countWidth]
  · rw [Law.holds,wide,E.make_eval,Op.eval,oldEq,bitEq,val,narrow_or bound tiny]

end Owned
end Oath.Wasm.LLVM.Loops
