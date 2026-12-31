import Oath.X64.Places

namespace Oath.X64.Structural.Storage
open Oath.BIR (Bounds Loc)
open Oath.BIR.Generic (Datum Form Shape Site Integer Arithmetic)
set_option backward.match.sparseCases false

-- An initialized value constrains only live bytes. In particular neither
-- array tail padding nor inactive variant payloads are read as fields.
structure Chunk where
  off : Nat
  bytes : Nat
  value : Nat

def fields : Datum → Option (Form × List Datum)
  | .record d xs => some (.record d,xs)
  | .tuple xs => some (.tuple,xs)
  | .variant d k xs => some (.variant d k,xs)
  | _ => none

def tag (off : Nat) : Form → List Chunk
  | .variant _ k => [⟨off,8,k⟩]
  | _ => []

def arrayChunks (off w n : Nat) : Datum → Option (List Chunk)
  | .owned width size a => do
    guard (w = width ∧ n = size)
    return (List.range n).map fun i => ⟨off+i*stride w,stride w,a i⟩
  | _ => none

def chunks (ts : Table) : Nat → Place → Datum → Option (List Chunk)
  | 0,_,_ => none
  | depth+1,p,v => do
    match p.fmt with
    | .word w =>
      let x ← v.asWord
      guard (x < 2^w)
      return [⟨p.off,8,x⟩]
    | .owned w n => arrayChunks p.off w n v
    | .product .. =>
      let (f,vs) ← fields v
      let ps ← p.children ts f
      guard (ps.length = vs.length)
      let xs ← (ps.zip vs).mapM fun (child,x) => chunks ts depth child x
      return tag p.off f ++ xs.flatten
    | .view _ => none

def scale (bytes : Nat) := if bytes == 8 then 3 else if bytes == 4 then 2 else
  if bytes == 2 then 1 else 0

-- RAX supplies a store or receives a zero-extended load. The SIB has
-- either RCX or no index. The base is RSP (local) or RDX (caller).
def access (store : Bool) (bytes base index off : Nat) : Fields :=
  let ps := if bytes == 8 then [0x48] else if store && bytes == 2 then [0x66] else []
  let op := if store then (if bytes == 1 then 0x88 else 0x89)
    else if bytes == 1 then 0x1b6 else if bytes == 2 then 0x1b7 else 0x8b
  field ps op ⟨2,0,4⟩ 0 off ⟨scale bytes,index,base⟩

theorem addressing (w : Nat) (valid : scalar w = true) (store : Bool) (base : Nat)
    (small : off < 2^31) :
    let a := (access store (stride w) base 1 off).address
    a.rip = false ∧ a.base = some base ∧ a.index = some 1 ∧ a.scale = stride w ∧
      a.offset = (off : Int) := by
  have widths : w = 1 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by
    simp only [scalar,List.contains_cons,Bool.or_eq_true,List.contains_nil,
      Bool.false_eq_true,or_false,Nat.beq_eq_true_eq] at valid
    exact valid
  have size : 2^(scale (stride w)) = stride w := by
    rcases widths with rfl|rfl|rfl|rfl|rfl <;> rfl
  have ext : (access store (stride w) base 1 off).head.x = 0 ∧
      (access store (stride w) base 1 off).head.b = 0 := by
    change (access store (stride w) 0 1 0).head.x = 0 ∧
      (access store (stride w) 0 1 0).head.b = 0
    rcases widths with rfl|rfl|rfl|rfl|rfl <;> cases store <;> decide +kernel
  have hi : off < 256^4/2 := small
  simp only [Fields.address,ext.1,ext.2]
  refine ⟨rfl,rfl,rfl,size,?_⟩
  change (if off < 256^4/2 then (off : Int) else (off : Int) - 256^4) = _
  exact ite_eq_left hi

-- Evaluate the actual SIB in the instruction machine. The address uses
-- mathematical addition because the entire element is in the mapping.
theorem effective {s : State} (valid : scalar w = true) (store : Bool)
    (small : off < 2^31) (ptr : s.component (some base) = .ok addr)
    (ix : s.gp GP.rcx = .ok i) (limit : addr+(off+i*stride w) < 2^64) :
    s.address (access store (stride w) base 1 off).address = .ok (addr+(off+i*stride w)) := by
  obtain ⟨rip,b,x,scale,disp⟩ := addressing w valid store base small
  have index : s.component (some 1) = .ok i := ix
  simp only [State.address,rip,b,x,scale,disp,Bool.false_eq_true,↓reduceIte,ptr,index]
  change Except.ok (Word.wrap 64 ((addr : Int) + i * (stride w : Int) + off)) = _
  have shape : (addr : Int) + i * (stride w : Int) + off = ↑(addr+(off+i*stride w)) := by
    rw [Nat.add_comm off,← Nat.add_assoc,Int.natCast_add,Int.natCast_add,Int.natCast_mul]
  rw [shape,Word.wrap]
  change Except.ok ((↑(addr+(off+i*stride w)) % (↑(2^64 : Nat) : Int)).toNat) = _
  rw [← Int.natCast_emod,Nat.mod_eq_of_lt limit,Int.toNat_natCast]

theorem element_fits (lt : i < n) (w : Nat) :
    i*stride w + stride w ≤ (Format.owned w n).size := by
  have room := Nat.mul_le_mul_right (stride w) lt
  rw [Nat.succ_mul,Nat.mul_comm n] at room
  apply Nat.le_trans room
  apply Nat.le_of_add_le_add_right (b := 7)
  have rem : (stride w*n+7)%8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  exact (Nat.div_add_mod (stride w*n+7) 8) ▸
    Nat.add_le_add_left rem (8*((stride w*n+7)/8))

def put (c : Chunk) : Asm := [mov 0 c.value,.fixed (access true c.bytes 4 4 c.off)]

def counted (key : Label) (n : Nat) (body : Asm) : Asm :=
  if n == 0 then [] else
    [mov 1 n,.mark key,modReg 0x83 5 1 [0x48] 1] ++ body ++ [whenCC 5 key]

-- Qword copies include padding. Two distinct homes are disjoint, and
-- the frame contract makes the entire rounded extent readable.
def copy (k : Site) (index : Nat) (src dst : Place) : Option Asm := do
  guard (src.fmt = dst.fmt)
  let n := src.fmt.size/8
  if n ≤ 2 then return (List.range n).flatMap fun i =>
    [load 0 (src.off+8*i),save 0 (dst.off+8*i)]
  return counted (.localAt k index) n
    [.fixed (access false 8 4 1 src.off),.fixed (access true 8 4 1 dst.off)]

def fill (k : Site) (src dst : Place) (w n : Nat) : Option Asm := do
  guard (src.fmt = .word w ∧ dst.fmt = .owned w n)
  -- Broadcast the scalar into all lanes of RAX. The high half of MUL
  -- is dead; even a one-byte array owns its final rounded qword.
  let repeatWord := (2^64-1)/(2^(8*stride w)-1)
  let init := [load 0 src.off] ++ (if w == 64 then [] else [mov 2 repeatWord,modReg 0xf7 4 2])
  return init ++ counted (.localAt k 0) (dst.fmt.size/8) [.fixed (access true 8 4 1 dst.off)]

def make (ts : Table) (l : Layout) (k : Site) (dst : Place) (f : Form)
    (args : List Nat) : Option Asm := do
  let ps ← dst.children ts f
  guard (ps.length = args.length)
  let parts ← (ps.zip args).zipIdx.mapM fun ((p,i),j) => do
    copy k j (← l.get (.reg i)) p
  return (tag dst.off f).flatMap put ++ parts.flatten

def array (l : Layout) (dst : Place) (w : Nat) (args : List Nat) : Option Asm := do
  guard (dst.fmt = .owned w args.length)
  let parts ← args.zipIdx.mapM fun (x,i) => do
    let src ← l.get (.reg x)
    guard (src.fmt = .word w)
    return [load 0 src.off,.fixed (access true (stride w) 4 4 (dst.off+i*stride w))]
  return parts.flatten

def length (p : Place) : Option Part :=
  match p.fmt with
  | .owned _ n => some (mov 0 n)
  | .view _ => some (load 0 (p.off+8))
  | _ => none

def indexGuard (k : Site) (b : Bounds) (len : Part) : Asm :=
  if b = .proved then [] else [len,modReg 0x39 0 1,whenCC 3 (.fault k.definition 3)]

def indexed (k : Site) (b : Bounds) (store : Bool) (p ix value : Place)
    (shape : Shape) : Option Asm := do
  guard (p.fmt.sequence = some shape ∧ ix.fmt = .word 64 ∧ value.fmt = .word shape.width)
  let len ← length p
  let bounds := [load 1 ix.off] ++ indexGuard k b len
  let bytes := stride shape.width
  match p.fmt with
  | .owned .. =>
    let op := Part.fixed (access store bytes 4 1 p.off)
    return bounds ++ (if store then [load 0 value.off,op] else [op,save 0 value.off])
  | .view _ =>
    guard (!store)
    return bounds ++ [load 2 p.off,.fixed (access false 4 2 1 0),save 0 value.off]
  | _ => none

-- A proved division has neither an explicit zero check nor an overflow
-- branch. Generic still checks both hypotheses before the row can pass.
def provedALU (k : Site) (t : Integer) (op : Arithmetic) : Asm :=
  if op = .div ∨ op = .rem then
    let body := if t.signed then
        extend t.bits 0 ++ extend t.bits 1 ++ [.fixed (field [0x48] 0x99),modReg 0xf7 7 1]
      else [mov 2 0,modReg 0xf7 6 1]
    body ++ (if op = .rem then [modReg 0x89 2 0] else []) ++ narrow t.bits
  else arithmetic k t op false

def noBranch (xs : Asm) := xs.all fun x => !(x matches .rel ..)

theorem eliminated (k : Site) (t : Integer) (op : Arithmetic) (len : Part) :
    indexGuard k .proved len = [] ∧ noBranch (provedALU k t op) = true := by
  refine ⟨rfl,?_⟩
  have nar : noBranch (narrow t.bits) = true := by unfold narrow; split <;> rfl
  have ext (r : Nat) : noBranch (extend t.bits r) = true := by unfold extend; split <;> rfl
  unfold noBranch at *
  cases op <;> cases h : t.signed <;>
    simp only [provedALU,arithmetic,shiftBy,List.all_append,nar,ext,h,mov,sized,modReg,
      reduceCtorEq,or_self,or_true,true_or,↓reduceIte,List.all_cons,List.all_nil,
      Bool.and_true,Bool.not_false,Bool.false_eq_true]

end Oath.X64.Structural.Storage
