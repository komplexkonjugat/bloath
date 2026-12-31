import Oath.X64.NumericLanes

namespace Oath.X64.Structural.Numeric
open Oath.BIR (Loc)
open Oath.BIR.Generic
open Storage (Format Table)
set_option backward.match.sparseCases false

def resolveType (m : V31.Module) (ts : Table) : V31.Kind → Option Format
  | .float w => do guard (FP.ofWidth w).isSome; return .word w
  | .floatLanes w n => do
    guard ((FP.ofWidth w).isSome && 0 < n && n ≤ 64)
    return .owned w n
  | .view _ | .slice _ => none
  | k => Storage.resolveType m ts k

def formats (m : V31.Module) : Table :=
  let rec loop : Nat → Table → Table
    | 0,ts => ts
    | n+1,ts =>
      let next := m.types.zipIdx.foldl (fun acc (k,i) =>
        if (acc.lookup i).isSome then acc else
        match resolveType m acc k with
        | some t => (i,t)::acc
        | none => acc) ts
      if next.length == ts.length then ts else loop n next
  loop m.types.length []

-- System V assigns the two register classes independently. Only
-- exhausted classes consume stack slots, in parameter order.
inductive Channel where
  | integer (reg : GP)
  | vector (f : FP) (reg : GP)
  | stack (index : Nat)

structure Input where
  slot : Nat
  width : Nat
  channel : Channel

structure Signature where
  params : List Input
  result : Option FP

def signature (m : V31.Module) (f : V31.Function) : Option Signature := do
  let mut gp := SysV.integers
  let mut vec := SysV.vectors
  let mut stack := 0
  let mut args := []
  for param in f.params do
    let (slot,.word w) ← BIR.Opt.Release.parameter m f param | none
    let ty ← V31.nth m.types param.ty
    let mut loc := Channel.stack stack
    if let .float bits := ty then
      guard (bits = w)
      if let r::rs := vec then
        loc := .vector (← FP.ofWidth bits) r
        vec := rs
      else stack := stack+1
    else if let r::rs := gp then
      loc := .integer r
      gp := rs
    else stack := stack+1
    args := Input.mk slot w loc :: args
  let result := match V31.nth m.types f.result with
    | some (.float w) => FP.ofWidth w
    | _ => none
  return ⟨args.reverse,result⟩

structure Plan extends Storage.Plan where
  signatures : List (Nat × Signature)

def plan (m : V31.Module) : Option Plan := do
  let fs ← m.frames.mapM fun ff => do return (ff.fn,← Storage.abi m ff.fn)
  let sigs ← fs.mapM fun (f,_) => do return (f.id,← signature m f)
  let out := fs.foldl (fun n f => max n (f.2.length-6)) 0
  let ts := formats m
  let ls ← fs.mapM fun (f,ps) => Storage.arrange ts out f ps
  let p : Program := ⟨m.entry,ls.map (·.fn),m.image.code⟩
  guard (ls.all (Storage.fits p))
  let entry ← ls.find? fun l => l.fn.id == m.entry
  let name ← m.names.lookup m.entry
  return ⟨⟨p,ts,ls,⟨m.entry,name,entry.params⟩⟩,sigs⟩

def read (bir : V31.Bytes) : Option Plan := do
  let m ← V31.decodeModule bir
  guard (m.target = BIR.Opt.Release.Platform.linux.name)
  plan m

theorem linked (ok : read bir = some p) :
    ∃ m, V31.decodeModule bir = some m ∧ V31.decode bir = some m.image ∧
      m.target = BIR.Opt.Release.Platform.linux.name ∧ plan m = some p ∧
      p.program.code = m.image.code ∧ p.program.entry = m.entry ∧
      ∀ l ∈ p.layouts, Storage.fits p.program l = true := by
  obtain ⟨m,decode,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at h
  split at h
  · next target =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨m,decode,Option.map_eq_some_iff.mpr ⟨_,decode,rfl⟩,target,h,?_⟩
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard] at h
    split at h
    · next valid =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨rfl,rfl,List.all_eq_true.mp valid⟩
    · contradiction
  · contradiction

def header (p : Plan) (l : Layout) : Option Asm := do
  let sig ← p.signatures.lookup l.fn.id
  let n := (l.fn.frame p.program).locals
  let args ← sig.params.mapM fun a => do
    let d ← word l (.slot a.slot) a.width
    let get := match a.channel with
      | .integer r => modReg 0x89 (r.val%8) 0 [if r.val < 8 then 0x48 else 0x4c]
      | .vector f r => moveBits f.width r.val 0 false
      | .stack i => load 0 (n+8+8*i)
    return [get] ++ narrow a.width ++ [save 0 d]
  let clear := Part.fixed (field [0x41] 0xc7 ⟨0,0,2⟩)
  return [.mark (.entry l.fn.id)] ++ reserve n ++ [clear] ++ args.flatten ++
    [jump (.site ⟨l.fn.id,0,0⟩)]

def call (p : Plan) (l : Layout) (k : Site) (d w fn : Nat)
    (bs : List BIR.Generic.Binding) : Option Asm := do
  let g ← p.find fn
  let sig ← p.signatures.lookup fn
  let dst ← word l (.reg d) w
  guard (sig.params.length = bs.length ∧ g.fn.result = w)
  let args ← sig.params.mapM fun a => do
    let b ← bs.find? fun b => b.slot == a.slot
    let src ← (← l.get b.src).project p.types b.path
    guard (b.type = .leaf (.word a.width) ∧ src.fmt = .word a.width)
    match a.channel with
    | .integer r => return [load r.val src.off]
    | .vector f r => return [xmm f r.val src.off]
    | .stack i => guard (i < p.program.outgoing); return [load 0 src.off,save 0 (8*i)]
  let result := match sig.result with
    | none => []
    | some f => [moveBits f.width 0 0 false]
  return args.flatten ++ [.rel .call (.entry fn),.mark (.resume k),modReg 0x85 2 2,
    whenCC 5 (.leave l.fn.id)] ++ result ++ [save 0 dst]

def row (p : Plan) (l : Layout) (k : Site) (a : Action) : Option Asm := do
  let next := jump (.site {k with pc := k.pc+1})
  match a with
  | .fp d op => return (← scalarOp l k d op) ++ [next]
  | .simd d t op _ => return (← simdOp p.program l k d t op) ++ [next]
  | .direct d w fn bs _ => return (← call p l k d w fn bs) ++ [next]
  | _ => Storage.row p.toPlan l k a

def labelled (p : Plan) (i : Site × Instruction) : Option Asm := do
  let l ← p.find i.1.definition
  return Part.mark (.site i.1) :: (← row p l i.1 i.2.action)

-- Mirror the raw RAX result into XMM0 on every floating return, even
-- on trap propagation, where both are zero. RDX is the separate code.
def epilogue (p : Plan) (l : Layout) : Option Asm := do
  let sig ← p.signatures.lookup l.fn.id
  let put := match sig.result with
    | none => []
    | some f => [moveBits f.width 0 0 true]
  let faults := [0,1,2,3].flatMap fun tag => Part.mark (.fault l.fn.id tag) :: raise l.fn.id tag
  return faults ++ [.mark (.leave l.fn.id)] ++ put ++ [.fixed (field [0x41] 0x89 ⟨0,2,2⟩),
    modReg 0x81 0 4 [0x48] (l.fn.frame p.program).locals,.fixed (field [] 0xc3)]

def lower (p : Plan) : Option Asm := do
  let first ← p.find p.program.entry
  let ls := Storage.order p.toPlan first
  guard (ls.length = p.layouts.length)
  let headers ← ls.mapM (header p)
  let exits ← ls.mapM (epilogue p)
  let body ← p.program.code.mapM (labelled p)
  return headers.flatten ++ body.flatten ++ exits.flatten

def emit (base : Nat) (p : Plan) : Option Binary := do assemble base (← lower p)

def matchesCode (base : Nat) (p : Plan) (bytes : Octets) :=
  (emit base p).any fun t => decide (t.listing.bytes = bytes)

theorem emitted (ok : emit base p = some t) :
    (∃ asm, lower p = some asm ∧ Encoding base asm t) ∧
    matchesCode base p t.listing.bytes = true := by
  have hit : matchesCode base p t.listing.bytes = true := by simp [matchesCode,ok]
  obtain ⟨_,code,out⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨⟨_,code,assembled out⟩,hit⟩

theorem bound_code (ok : matchesCode base p bytes = true) :
    ∃ t, emit base p = some t ∧ t.listing.bytes = bytes ∧
      decode base bytes = some t.pieces ∧ Partition base bytes t.pieces ∧
      t.pieces.flatMap Piece.bytes = bytes := by
  obtain ⟨t,code,hit⟩ := (Option.any_eq_true _ _).mp ok
  have eq := of_decide_eq_true hit
  obtain ⟨_,_,enc⟩ := (emitted code).1
  exact ⟨t,code,eq,eq ▸ enc.read,eq ▸ enc.part,enc.bytes.trans eq⟩

private theorem includes {items : List α} {f : α → Option Asm} (h : items.mapM f = some rows)
    (mem : i ∈ items) : ∃ xs ∈ rows, f i = some xs := by
  induction items generalizing rows with
  | nil => contradiction
  | cons a rest ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,head,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,tail,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,List.mem_cons_self,head⟩
    · obtain ⟨_,member,eq⟩ := ih tail later
      exact ⟨_,.tail _ member,eq⟩

theorem row_image (ok : emit base p = some t) (mem : (k,i) ∈ p.program.code) :
    ∃ l pc body, p.find k.definition = some l ∧ row p l k i.action = some body ∧
      address t.listing.symbols (.site k) = some pc ∧ t.Encodes pc body := by
  obtain ⟨_,code,enc⟩ := (emitted ok).1
  have all := enc.rows
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨headers,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,rows,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,inRows,label⟩ := includes rows mem
  obtain ⟨l,fn,h⟩ := Option.bind_eq_some_iff.mp label
  obtain ⟨body,bodyEq,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨before,_,rfl⟩ := List.mem_iff_append.mp inRows
  simp only [List.flatten_append,List.flatten_cons,List.append_assoc,List.cons_append] at all
  rw [← List.append_assoc headers.flatten before.flatten] at all
  obtain ⟨pc,key,fragment⟩ := all.slice
  exact ⟨l,pc,body,fn,bodyEq,key,fragment⟩

end Oath.X64.Structural.Numeric
