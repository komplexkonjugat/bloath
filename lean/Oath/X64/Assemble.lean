import Oath.X64.Runtime
import Oath.BIR.Generic.Decode

/- The first pass assigns addresses without using any displacement.
   The second uses exactly one signed rel32, measured from the end of
   the instruction. A fixup cannot change an instruction's size. -/
namespace Oath.X64.Structural
open Oath.BIR.Generic (Site)
set_option backward.match.sparseCases false

inductive Label where
  | entry (fn : Nat)
  | site (k : Site)
  | resume (k : Site)
  | localAt (k : Site) (index : Nat)
  | fault (fn tag : Nat)
  | leave (fn : Nat)
  deriving DecidableEq

abbrev Labels := List (Label × Nat)

def address (table : Labels) (key : Label) : Option Nat :=
  (table.find? fun l => decide (l.1 = key)).map Prod.snd

inductive Branch where
  | call | jump | cc (condition : Nat)

inductive Part where
  | mark (key : Label)
  | fixed (op : Fields)
  | rel (kind : Branch) (dest : Label)

abbrev Asm := List Part

def field (ps : Octets) (opcode : Nat) (m : Bits := ⟨0,0,0⟩)
    (imm : Nat := 0) (disp : Nat := 0) (sib : Bits := ⟨0,0,0⟩) : Fields :=
  let head : Header := if opcode < 256 then ⟨ps,opcode.toUInt8,0,0⟩
    else ⟨ps,0x0f,0,opcode-256⟩
  ⟨head,m,sib,disp,imm⟩

def Branch.field (b : Branch) (d : Nat) : Fields :=
  Structural.field [] (match b with
    | .call => 0xe8
    | .jump => 0xe9
    | .cc c => 0x180+c) (imm := d)

def Part.size : Part → Nat
  | .mark _ => 0
  | .fixed f => (Fields.codec.write f).length
  | .rel (.cc _) _ => 6
  | .rel _ _ => 5

def layout (pc : Nat) (xs : Asm) : Option Labels := do
  let (_,symbols) ← xs.foldlM (fun (atPC,acc) x => do
    match x with
    | .mark key =>
      guard (address acc key).isNone
      return (atPC,(key,atPC)::acc)
    | _ => return (atPC+x.size,acc)) (pc,[])
  return symbols

def fixup (next dest : Nat) : Option Nat :=
  if dest < next then
    if next-dest ≤ 2^31 then some (2^32-(next-dest)) else none
  else if dest-next < 2^31 then some (dest-next) else none

def resolve (table : Labels) (pc : Nat) (x : Part) : Option (Fields × Edge) := do
  match x with
  | .mark _ => none
  | .fixed f => return (f,.other)
  | .rel b key =>
    let dest ← address table key
    let d ← fixup (pc+x.size) dest
    match b with
    | .call => return (b.field d,.call dest)
    | .jump => return (b.field d,.branch dest)
    | .cc c => guard (c < 16); return (b.field d,.branch dest)

-- A boundary records the requested destination, independently of the
-- displacement written to the instruction. Compare both after decoding.
structure Listing where
  symbols : Labels
  bytes : Octets
  expected : List Boundary

def listing (base : Nat) (xs : Asm) : Option Listing := do
  let symbols ← layout base xs
  let (_,chunks,bounds) ← xs.foldlM (fun (pc,chunks,bs) x => do
    if x matches .mark _ then return (pc,chunks,bs)
    let (f,edge) ← resolve symbols pc x
    let bytes := Fields.codec.write f
    guard (bytes.length = x.size)
    return (pc+x.size,bytes::chunks,Boundary.mk pc x.size edge::bs))
    (base,[],[])
  return ⟨symbols,chunks.reverse.flatten,bounds.reverse⟩

structure Text where
  listing : Listing
  lines : List Line

def internal (ls : List Line) (l : Line) :=
  match l.edge with
  | .call t | .branch t => ls.any (fun k => k.pc == t)
  | .other => true
  | _ => false

-- Read the decoded instructions against the symbolic program in lockstep.
-- This also checks labels on cold paths and the return PC just after CALL.
def reads (table : Labels) (pc : Nat) : Asm → List Line → Bool
  | [],ls => ls.isEmpty
  | .mark key :: xs,ls =>
    decide (address table key = some pc) && reads table pc xs ls
  | x::xs,l::ls =>
    (resolve table pc x).any (fun (op,edge) =>
      l.pc == pc && l.inst.length == x.size && decide (l.edge = edge) &&
      decide (encode l.inst = Fields.codec.write op)) &&
    reads table (pc+x.size) xs ls
  | _,_ => false

def assemble (base : Nat) (xs : Asm) : Option Text := do
  let book ← listing base xs
  let ls ← agree base book.bytes book.expected
  guard (ls.all (internal ls) && reads book.symbols base xs ls)
  return ⟨book,ls⟩

theorem assembled (ok : assemble base xs = some text) :
    listing base xs = some text.listing ∧
    decodeStream base text.listing.bytes = some text.lines ∧
    text.lines.map Line.boundary = text.listing.expected ∧
    Stream.Partition base text.listing.bytes text.lines ∧
    text.lines.flatMap (fun l => encode l.inst) = text.listing.bytes ∧
    (∀ l ∈ text.lines, internal text.lines l = true) ∧
    reads text.listing.symbols base xs text.lines = true := by
  obtain ⟨book,plan,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ls,matchBytes,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨read,eq,_⟩ := agree_sound matchBytes
  simp only [guard] at h
  split at h
  · next valid =>
    cases h
    have part := (stream_sound read).1
    obtain ⟨edges,labels⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨plan,read,eq,part,part.bytes,List.all_eq_true.mp edges,labels⟩
  · contradiction

theorem destination (ok : assemble base xs = some text) (mem : l ∈ text.lines)
    (edge : l.edge = .branch t ∨ l.edge = .call t) :
    displacement (l.pc+l.inst.length) l.inst.fields.imm
      (8*l.inst.fields.head.immBytes l.inst.fields.modRM) = some t ∧
    ∃ k ∈ text.lines, k.pc = t := by
  obtain ⟨_,_,_,part,_,localEdges,_⟩ := assembled ok
  have hit := localEdges l mem
  have dest := (part.member mem).2.2.2
  unfold internal at hit
  rcases edge with eq|eq <;> rw [eq] at hit dest
  all_goals
    obtain ⟨k,hk,eq⟩ := List.any_eq_true.mp hit
    exact ⟨dest,k,hk,Nat.eq_of_beq_eq_true eq⟩

theorem fetch {m : ByteMap} (ok : assemble base xs = some text) (mem : l ∈ text.lines)
    (mapped : m.Executable base text.listing.bytes) : m.fetch l.pc = some l.inst :=
  (assembled ok).2.2.2.1.fetch mapped mem

-- A fragment can be sliced at a BIR label without losing the global
-- table. In particular, backwards edges retain the same resolution.
def Text.Encodes (t : Text) (pc : Nat) : Asm → Prop
  | [] => True
  | .mark key :: xs => address t.listing.symbols key = some pc ∧ t.Encodes pc xs
  | x::xs =>
    (∃ l ∈ t.lines, ∃ op, resolve t.listing.symbols pc x = some (op,l.edge) ∧
      l.pc = pc ∧ l.inst.length = x.size ∧ encode l.inst = Fields.codec.write op) ∧
    t.Encodes (pc+x.size) xs

theorem encodes {t : Text} (ok : reads t.listing.symbols pc xs ls = true)
    (sub : ∀ l ∈ ls, l ∈ t.lines) : t.Encodes pc xs := by
  induction xs generalizing pc ls with
  | nil => exact True.intro
  | cons x xs ih =>
    cases x with
    | mark k =>
      obtain ⟨key,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨of_decide_eq_true key,ih tail sub⟩
    | fixed | rel =>
      all_goals
        cases ls with
        | nil => contradiction
        | cons l ls =>
          obtain ⟨line,tail⟩ := Bool.and_eq_true_iff.mp ok
          refine ⟨?_,ih tail (fun _ h => sub _ (List.mem_cons_of_mem _ h))⟩
          obtain ⟨⟨op,edge⟩,res,h⟩ := (Option.any_eq_true _ _).mp line
          simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at h
          rw [← h.1.2] at res
          exact ⟨l,sub _ List.mem_cons_self,op,res,h.1.1.1,h.1.1.2,h.2⟩

theorem Text.Encodes.slice {t : Text} {before body after : Asm}
    (h : t.Encodes start (before ++ .mark key :: (body ++ after))) :
    ∃ pc, address t.listing.symbols key = some pc ∧ t.Encodes pc body := by
  induction before generalizing start with
  | cons x xs ih => cases x <;> exact ih h.2
  | nil =>
    refine ⟨start,h.1,?_⟩
    have all : t.Encodes start (body ++ after) := h.2
    clear h
    induction body generalizing start with
    | nil => exact True.intro
    | cons x xs ih => cases x <;> exact ⟨all.1,ih all.2⟩

end Oath.X64.Structural
