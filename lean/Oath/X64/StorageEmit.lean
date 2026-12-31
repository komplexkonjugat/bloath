import Oath.X64.Addressing

namespace Oath.X64.Structural.Storage
open Oath.BIR (Loc)
open Oath.BIR.Generic (Site Action Instruction)
open Oath.BIR.Generic.V31 (nth)
open Oath.BIR.Opt.Release (Param)
set_option backward.match.sparseCases false

-- Save every incoming integer channel before using RCX or RDX. A pair
-- may straddle the register/stack boundary. The callee and the caller
-- use the same flattened parameter order.
def slots (t : Param) (a : Place) : Option (List (Nat × Nat)) := do
  match t with
  | .word w =>
    guard (scalar w && decide (a.fmt = .word w))
    return [(a.off,w)]
  | .view size =>
    guard (a.fmt = .view size)
    return [(a.off,64),(a.off+8,64)]

def incoming (n : Nat) (i off w : Nat) : Asm :=
  let get := match nth SysV.integers i with
    | some r => modReg 0x89 (r.val%8) 0 [if r.val < 8 then 0x48 else 0x4c]
    | none => load 0 (n+8+8*(i-6))
  [get] ++ narrow w ++ [save 0 off]

-- Validate the original 64-bit count, including a fixed array extent.
-- An empty view needs no base. The shift cannot lose bits after the
-- 48-bit limit; carry rejects even an exclusive end of exactly 2^64.
def descriptor (fn i off : Nat) (size : Option Nat) : Asm :=
  let bad := Label.fault fn 3
  let done := Label.localAt ⟨fn,0,0⟩ (i+1)
  let fixed := match size with
    | some n => [mov 1 n,modReg 0x39 1 0,whenCC 5 bad]
    | none => []
  [load 0 (off+8),mov 1 (2^48),modReg 0x39 1 0,whenCC 3 bad] ++ fixed ++
    [modReg 0x85 0 0,whenCC 4 done,load 1 off,modReg 0x85 1 1,whenCC 4 bad,
      modReg 0xc1 4 0 [0x48] 2,modReg 0x01 1 0,whenCC 2 bad,.mark done]

def entry (p : Plan) (l : Layout) : Option Asm := do
  let n := (l.fn.frame p.program).locals
  let params ← l.params.zipIdx.mapM fun ((s,t),i) => do
    let a ← l.get (.slot s)
    let check := match t with
      | .view size => descriptor l.fn.id i a.off size
      | .word _ => []
    return (← slots t a,check)
  let args := (params.flatMap Prod.fst).zipIdx.flatMap fun ((off,w),i) => incoming n i off w
  let clear := Part.fixed (field [0x41] 0xc7 ⟨0,0,2⟩)
  return reserve n ++ [clear] ++ args ++ params.flatMap Prod.snd ++ [jump (.site ⟨l.fn.id,0,0⟩)]

def call (p : Plan) (l : Layout) (k : Site) (d w fn : Nat)
    (bs : List BIR.Generic.Binding) : Option Asm := do
  let g ← p.find fn
  let dst ← l.get (.reg d)
  guard (g.params.length = bs.length ∧ dst.fmt = .word w ∧ g.fn.result = w)
  let args ← g.params.mapM fun (s,t) => do
    let b ← bs.find? fun b => b.slot == s
    let src ← (← l.get b.src).project p.types b.path
    guard (b.type = match t with
      | .word width => .leaf (.word width)
      | .view size => .slice 32 size)
    slots t src
  let moves := args.flatten.zipIdx.flatMap fun ((off,_),i) =>
    match nth SysV.integers i with
    | some r => [load r.val off]
    | none => [load 0 off,save 0 (8*(i-6))]
  return moves ++ [.rel .call (.entry fn),.mark (.resume k),modReg 0x85 2 2,
    whenCC 5 (.leave l.fn.id),save 0 dst.off]

def operations (l : Layout) (k : Site) (mode : BIR.Bounds) (c : BIR.Generic.Check) : Option Asm := do
  let reg := fun i => l.get (.reg i)
  let slot := fun i => l.get (.slot i)
  match c with
  | .load d s i shape => indexed k mode false (← slot s) (← reg i) (← reg d) shape
  | .store s i x shape => indexed k mode true (← slot s) (← reg i) (← reg x) shape
  | .arithmetic d t op x y =>
    let u ← reg x
    let v ← reg y
    let dst ← reg d
    guard (scalar t.bits && t.bits != 1 && !(mode matches .indexMax _) &&
      decide (u.fmt = .word t.bits ∧ v.fmt = u.fmt ∧ dst.fmt = u.fmt))
    let alu := if mode = .proved then provedALU k t op else arithmetic k t op true
    return [load 0 u.off,load 1 v.off] ++ alu ++ [save 0 dst.off]
  | _ => none

def row (p : Plan) (l : Layout) (k : Site) (a : Action) : Option Asm := do
  let reg := fun i => l.get (.reg i)
  let slot := fun i => l.get (.slot i)
  let next := jump (.site {k with pc := k.pc+1})
  let done := fun (xs : Asm) => some (xs ++ [next])
  let extract := fun d src path => do
    let fromPlace ← (← l.get src).project p.types path
    done (← copy k 0 fromPlace (← reg d))
  match a with
  | .copy d x _ => done (← copy k 0 (← l.get x) (← l.get d))
  | .fill d n x w => done (← fill k (← reg x) (← reg d) w n)
  | .array d (some w) args => done (← array l (← reg d) w args)
  | .make d f args => done (← make p.types l k (← reg d) f args)
  | .extract d src path => extract d src path
  | .update s x path _ =>
    let dst ← (← slot s).project p.types path
    done (← copy k 0 (← reg x) dst)
  | .variantRead d id src tag i _ => extract d src [(.variant id tag,i)]
  | .enumTag d w id x =>
    let src ← reg x
    let dst ← reg d
    let .product 8 _ arms := src.fmt | none
    guard (arms.all (fun (f,_) => match f with
      | .variant decl tag => decl == id && tag < 2^w
      | _ => false) && decide (dst.fmt = .word w))
    done [load 0 src.off,save 0 dst.off]
  | .baked d init =>
    let xs ← chunks p.types (p.types.length+1) (← reg d) (← init.eval)
    done (xs.flatMap put)
  | .length d s shape =>
    let src ← slot s
    let dst ← reg d
    guard (src.fmt.sequence = shape ∧ dst.fmt = .word 64)
    done [← length src,save 0 dst.off]
  | .guard c mode =>
    let ops ← operations l k mode c
    guard (mode != .proved || noBranch ops)
    done ops
  | .direct d w fn bs _ => done (← call p l k d w fn bs)
  | _ => Structural.row p.program l.fn k a

theorem proved_row (ok : row p l k (.guard op .proved) = some body) :
    ∃ ops, noBranch ops = true ∧ body = ops ++ [jump (.site {k with pc := k.pc+1})] := by
  rw [row] at ok
  obtain ⟨ops,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok
  · next valid =>
    cases ok
    exact ⟨ops,valid,rfl⟩
  · contradiction

def labelled (p : Plan) (i : Site × Instruction) : Option Asm := do
  let l ← p.find i.1.definition
  return Part.mark (.site i.1) :: (← row p l i.1 i.2.action)

def header (p : Plan) (l : Layout) : Option Asm := do
  return Part.mark (.entry l.fn.id) :: (← entry p l)

def order (p : Plan) (first : Layout) :=
  first :: p.layouts.filter (fun l => l.fn.id != p.program.entry)

def lower (p : Plan) : Option Asm := do
  let first ← p.find p.program.entry
  let ls := order p first
  let headers ← ls.mapM (header p)
  let body ← p.program.code.mapM (labelled p)
  let leaves := ls.flatMap fun l =>
    [.mark (.fault l.fn.id 3)] ++ raise l.fn.id 3 ++ leave p.program l.fn
  return headers.flatten ++ body.flatten ++ leaves

def emit (base : Nat) (p : Plan) : Option Text := do assemble base (← lower p)

def matchesCode (base : Nat) (p : Plan) (bytes : Octets) :=
  (emit base p).any fun t => decide (t.listing.bytes = bytes)

theorem emitted (ok : emit base p = some t) :
    (∃ asm, lower p = some asm ∧ assemble base asm = some t ∧ t.Encodes base asm) ∧
    decodeStream base t.listing.bytes = some t.lines ∧
    Stream.Partition base t.listing.bytes t.lines ∧
    t.lines.flatMap (fun l => encode l.inst) = t.listing.bytes ∧
    t.lines.map Line.boundary = t.listing.expected ∧
    matchesCode base p t.listing.bytes = true := by
  have hit : matchesCode base p t.listing.bytes = true := by simp [matchesCode,ok]
  obtain ⟨asm,code,out⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,read,bounds,part,bytes,_,check⟩ := assembled out
  exact ⟨⟨asm,code,out,encodes check (fun _ x => x)⟩,read,part,bytes,bounds,hit⟩

theorem bound_code (ok : matchesCode base p bytes = true) :
    ∃ t, emit base p = some t ∧ t.listing.bytes = bytes ∧
      decodeStream base bytes = some t.lines ∧ Stream.Partition base bytes t.lines ∧
      t.lines.flatMap (fun l => encode l.inst) = bytes := by
  obtain ⟨t,code,hit⟩ := (Option.any_eq_true _ _).mp ok
  have eq := of_decide_eq_true hit
  obtain ⟨_,read,part,out,_⟩ := emitted code
  exact ⟨t,code,eq,eq ▸ read,eq ▸ part,out.trans eq⟩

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
      exact ⟨_,List.mem_cons_of_mem _ member,eq⟩

theorem row_image (ok : emit base p = some t) (mem : (k,i) ∈ p.program.code) :
    ∃ l pc body, p.find k.definition = some l ∧ row p l k i.action = some body ∧
      address t.listing.symbols (.site k) = some pc ∧ t.Encodes pc body := by
  obtain ⟨⟨_,code,_,all⟩,_⟩ := emitted ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨headers,_,h⟩ := Option.bind_eq_some_iff.mp h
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

theorem prologues (ok : emit base p = some t) :
    ∃ first, p.find p.program.entry = some first ∧ ∀ l ∈ order p first,
      ∃ pc tail, address t.listing.symbols (.entry l.fn.id) = some pc ∧
        t.Encodes pc (reserve (l.fn.frame p.program).locals ++ tail) := by
  obtain ⟨⟨_,code,_,all⟩,_⟩ := emitted ok
  obtain ⟨first,find,h⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,heads,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨first,find,?_⟩
  intro l mem
  obtain ⟨_,member,lab⟩ := includes heads mem
  obtain ⟨body,ent,h⟩ := Option.bind_eq_some_iff.mp lab
  cases h
  obtain ⟨_,_,rfl⟩ := List.mem_iff_append.mp member
  simp only [List.flatten_append,List.flatten_cons,List.append_assoc,List.cons_append] at all
  obtain ⟨pc,key,fragment⟩ := all.slice
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ent
  cases h
  simp only [List.append_assoc] at fragment
  exact ⟨pc,_,key,fragment⟩

end Oath.X64.Structural.Storage
