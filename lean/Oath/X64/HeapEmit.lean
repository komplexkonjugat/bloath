import Oath.X64.HeapRows

namespace Oath.X64.Structural.Heap
open Oath.BIR.Generic (Site Instruction)
set_option backward.match.sparseCases false

-- Descriptor checks and exit loops have separate function-local
-- symbols. Row-local copy loops can use every index at site 0.0.
def prologueKey (fn i : Nat) := Label.fault fn (64+2*i)
def cleanupKey (fn i : Nat) := Label.fault fn (65+2*i)

def header (p : Plan) (l : Layout) : Option Asm := do
  let init := (← p.allocations l).flatMap fun (off,_) => zero off
  let body ← Storage.entry p.toPlan l
  let code := body.flatMap fun part => match part with
    | .rel b (.localAt _ i) => [Part.rel b (prologueKey l.fn.id i)]
    | .mark (.localAt _ i) => [.mark (prologueKey l.fn.id i)]
    | .rel .jump (.site _) => init ++ [part]
    | _ => [part]
  return .mark (.entry l.fn.id) :: code

def epilogue (p : Plan) (l : Layout) : Option Asm := do
  let buffers ← p.allocations l
  let fn := l.fn.id
  let n := (l.fn.frame p.program).locals
  let cleanup := buffers.zipIdx.flatMap fun ((off,w),i) => dispose (cleanupKey fn i) off w
  let preserve := if buffers.isEmpty then [] else
    [save 0 (n-16),save 2 (n-8)] ++ cleanup ++ [load 0 (n-16),load 2 (n-8)]
  let faults := [3,limit].flatMap fun tag => Part.mark (.fault fn tag) :: raise fn tag
  return faults ++ (leave p.program l.fn).flatMap fun part => match part with
    | .mark (.leave _) => part :: preserve
    | _ => [part]

def labelled (i : Imports) (p : Plan) (x : Site × Instruction) : Option Asm := do
  let l ← p.find x.1.definition
  return Part.mark (.site x.1) :: (← row i p l x.1 x.2.action)

def lower (i : Imports) (p : Plan) : Option Asm := do
  let first ← p.find p.program.entry
  let ls := Storage.order p.toPlan first
  guard (ls.length = p.layouts.length)
  let headers ← ls.mapM (header p)
  let body ← p.program.code.mapM (labelled i p)
  let leaves ← ls.mapM (epilogue p)
  return headers.flatten ++ body.flatten ++ leaves.flatten

def Imports.labels (i : Imports) : Labels :=
  [(symbol .alloc,i.alloc),(symbol .realloc,i.realloc),(symbol .free,i.free)]

def listing (i : Imports) (base : Nat) (xs : Asm) : Option Listing := do
  let locals ← layout base xs
  guard (i.labels.all fun (key,_) => (address locals key).isNone)
  let symbols := i.labels ++ locals
  let (_,chunks,bounds) ← xs.foldlM (fun (pc,chunks,bs) x => do
    if x matches .mark _ then return (pc,chunks,bs)
    let (f,edge) ← resolve symbols pc x
    let bytes := Fields.codec.write f
    guard (bytes.length = x.size)
    return (pc+x.size,bytes::chunks,Boundary.mk pc x.size edge::bs))
    (base,[],[])
  return ⟨symbols,chunks.reverse.flatten,bounds.reverse⟩

def closed (i : Imports) (ls : List Line) (l : Line) :=
  internal ls l || match l.edge with
    | .call dest => (i.service dest).isSome
    | _ => false

def assemble (i : Imports) (base : Nat) (pool : Octets) (xs : Asm) : Option Text := do
  let book ← listing i base xs
  let ls ← agree base book.bytes book.expected
  let code := pages base book.bytes.length
  let ro := pages i.pool pool.length
  guard (i.valid code ro && code.separate ro && i.pool > 0 && i.pool+pool.length < 2^64 &&
    ls.all (closed i ls) && reads book.symbols base xs ls)
  return ⟨book,ls⟩

def emit (i : Imports) (base : Nat) (p : Plan) : Option Text := do
  assemble i base p.pool.bytes (← lower i p)

def matchesCode (i : Imports) (base : Nat) (p : Plan) (bytes pool : Octets) :=
  (emit i base p).any fun t => decide (t.listing.bytes = bytes ∧ p.pool.bytes = pool)

structure Encoding (i : Imports) (base : Nat) (p : Plan) (t : Text) : Prop where
  image : ∃ xs, lower i p = some xs ∧ assemble i base p.pool.bytes xs = some t ∧ t.Encodes base xs
  decoded : decodeStream base t.listing.bytes = some t.lines
  partition : Stream.Partition base t.listing.bytes t.lines
  encoded : t.lines.flatMap (fun l => encode l.inst) = t.listing.bytes
  boundaries : t.lines.map Line.boundary = t.listing.expected
  targets : ∀ l ∈ t.lines, internal t.lines l = true ∨
    ∃ dest kind, l.edge = .call dest ∧ i.service dest = some kind
  entries : i.valid (pages base t.listing.bytes.length) (pages i.pool p.pool.bytes.length) = true
  accepted : matchesCode i base p t.listing.bytes p.pool.bytes = true

theorem emitted (ok : emit i base p = some t) : Encoding i base p t := by
  have hit : matchesCode i base p t.listing.bytes p.pool.bytes = true := by simp [matchesCode,ok]
  obtain ⟨xs,code,h⟩ := Option.bind_eq_some_iff.mp ok
  have result := h
  obtain ⟨book,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ls,matchBytes,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨read,eq,_⟩ := agree_sound matchBytes
  simp only [guard] at h
  split at h
  · next valid =>
    cases h
    simp only [Bool.and_eq_true] at valid
    have part := (stream_sound read).1
    refine ⟨⟨xs,code,result,encodes valid.2 (fun _ x => x)⟩,read,part,part.bytes,eq,?_,
      valid.1.1.1.1.1,hit⟩
    intro l mem
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp valid.1.2 _ mem) with internal|ext
    · exact .inl internal
    · right
      split at ext
      · obtain ⟨kind,h⟩ := Option.isSome_iff_exists.mp ext
        exact ⟨_,kind,by assumption,h⟩
      · contradiction
  · contradiction

theorem bound_code (ok : matchesCode i base p bytes pool = true) :
    ∃ t, emit i base p = some t ∧ t.listing.bytes = bytes ∧ p.pool.bytes = pool ∧
      decodeStream base bytes = some t.lines ∧ Stream.Partition base bytes t.lines ∧
      t.lines.flatMap (fun l => encode l.inst) = bytes := by
  obtain ⟨t,code,hit⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨eq,rfl⟩ := of_decide_eq_true hit
  have h := emitted code
  exact ⟨t,code,eq,rfl,eq ▸ h.decoded,eq ▸ h.partition,h.encoded.trans eq⟩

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

theorem row_image (ok : emit i base p = some t) (mem : (k,ins) ∈ p.program.code) :
    ∃ l pc body, p.find k.definition = some l ∧ row i p l k ins.action = some body ∧
      address t.listing.symbols (.site k) = some pc ∧ t.Encodes pc body := by
  obtain ⟨_,code,_,all⟩ := (emitted ok).image
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨headers,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,rows,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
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

end Oath.X64.Structural.Heap
