import Oath.X64.NumericISA

namespace Oath.X64.Structural.Numeric
set_option backward.match.sparseCases false

inductive Piece where
  | line (l : Line)
  | extra (pc : Nat) (op : Special)

def Piece.bytes : Piece → Octets
  | .line l => encode l.inst
  | .extra _ op => op.bytes

def Piece.boundary : Piece → Boundary
  | .line l => l.boundary
  | .extra pc op => ⟨pc,op.bytes.length,.other⟩

def Piece.line? : Piece → Option Line
  | .line l => some l
  | _ => none

def walk (pc : Nat) (xs : Octets) : Nat → Option (List Piece)
  | 0 => if xs.isEmpty then some [] else none
  | n+1 => do
    if xs.isEmpty then return []
    match readInst xs with
    | some (i,rest) =>
      guard (pc+i.length < 2^64)
      let e ← i.edge pc
      return .line ⟨pc,i,e⟩ :: (← walk (pc+i.length) rest n)
    | none =>
      let (f,rest) ← Fields.codec.read xs
      let op ← special f
      guard (pc+op.bytes.length < 2^64)
      return .extra pc op :: (← walk (pc+op.bytes.length) rest n)

-- The original partition rule for each ordinary instruction, plus
-- exact, separately decodable fixed forms. No skipped bytes.
inductive Partition : Nat → Octets → List Piece → Prop where
  | nil : Partition pc [] []
  | line {l : Line} (endOk : l.pc+l.inst.length < 2^64)
      (resolved : l.inst.edge l.pc = some l.edge)
      (tail : Partition (l.pc+l.inst.length) rest ls) :
      Partition l.pc (encode l.inst ++ rest) (.line l::ls)
  | extra {op : Special} (endOk : pc+op.bytes.length < 2^64)
      (tail : Partition (pc+op.bytes.length) rest ls) :
      Partition pc (op.bytes ++ rest) (.extra pc op::ls)

theorem partitioned (ok : walk pc xs fuel = some ls) : Partition pc xs ls := by
  induction fuel generalizing pc xs ls with
  | zero =>
    cases xs with
    | nil => cases ok; exact .nil
    | cons => contradiction
  | succ n ih =>
    cases xs with
    | nil => cases ok; exact .nil
    | cons x xs =>
      rw [walk,ite_eq_right (show ¬ (x::xs).isEmpty = true from Bool.false_ne_true)] at ok
      split at ok
      · next i rest read =>
        simp only [guard] at ok
        split at ok
        · next bound =>
          obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨e,edge,ok⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨_,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
          cases ok
          rw [readInst_exact read]
          exact .line (l := ⟨pc,i,e⟩) bound edge (ih tail)
        · contradiction
      · obtain ⟨⟨f,rest⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨op,which,ok⟩ := Option.bind_eq_some_iff.mp ok
        simp only [guard] at ok
        split at ok
        · next bound =>
          obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨_,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
          cases ok
          rw [(Fields.codec.exactBytes read).2,special_exact which]
          exact .extra bound (ih tail)
        · contradiction

theorem Partition.bytes (ok : Partition pc xs ls) : ls.flatMap Piece.bytes = xs := by
  induction ok with
  | nil => rfl
  | line _ _ _ ih | extra _ _ ih => rw [List.flatMap_cons,ih]; rfl

theorem Partition.standard (ok : Partition pc xs ls) (all : ∀ l ∈ ls, l.line?.isSome = true) :
    Stream.Partition pc xs (ls.filterMap Piece.line?) := by
  induction ok with
  | nil => exact .nil
  | line bound edge _ ih =>
    exact .cons bound edge (ih fun _ mem => all _ (.tail _ mem))
  | extra => exact False.elim (Bool.false_ne_true (all _ (.head _)))

def Present (m : ByteMap) : Piece → Prop
  | .line l => m.fetch l.pc = some l.inst
  | .extra pc op => readSpecial (m.window pc 15) = some op ∧ m.Executable pc op.bytes

theorem Partition.fetch (part : Partition pc xs ls) (mapped : m.Executable pc xs)
    (mem : l ∈ ls) : Present m l := by
  induction part with
  | nil => contradiction
  | line _ _ _ ih =>
    obtain ⟨head,tail⟩ := ByteMap.split_exec mapped
    rcases List.mem_cons.mp mem with rfl|later
    · exact ByteMap.fetch_iff.mpr head
    · exact ih tail later
  | @extra pc _ _ op _ _ ih =>
    obtain ⟨head,tail⟩ := ByteMap.split_exec mapped
    rcases List.mem_cons.mp mem with rfl|later
    · obtain ⟨rest,eq⟩ := ByteMap.window_prefix head (special_roundtrip op).2.2.2.2
      exact ⟨by rw [eq]; exact read_special op rest,head⟩
    · exact ih tail later

def localEdge (ls : List Piece) (l : Piece) :=
  match l.boundary.edge with
  | .branch pc | .call pc => ls.any fun k => k.boundary.addr == pc
  | .other => true
  | _ => false

def decode (base : Nat) (xs : Octets) : Option (List Piece) := do
  let ls ← walk base xs xs.length
  guard (ls.all (localEdge ls))
  return ls

theorem decoded (ok : decode base xs = some ls) :
    Partition base xs ls ∧ ls.flatMap Piece.bytes = xs ∧
      ∀ l ∈ ls, localEdge ls l = true := by
  obtain ⟨_,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok
  · next valid =>
    cases ok
    exact ⟨partitioned h,(partitioned h).bytes,List.all_eq_true.mp valid⟩
  · contradiction

structure Binary extends Text where
  pieces : List Piece

def reads (table : Labels) (pc : Nat) : Asm → List Piece → Bool
  | [],ls => ls.isEmpty
  | .mark key::xs,ls => decide (address table key = some pc) && reads table pc xs ls
  | x::xs,l::ls =>
    (resolve table pc x).any (fun (op,edge) =>
      decide (l.boundary = ⟨pc,x.size,edge⟩ ∧ l.bytes = Fields.codec.write op)) &&
      reads table (pc+x.size) xs ls
  | _,_ => false

def Binary.Encodes (t : Binary) (pc : Nat) : Asm → Prop
  | [] => True
  | .mark key::xs => address t.listing.symbols key = some pc ∧ t.Encodes pc xs
  | x::xs =>
    (∃ l ∈ t.pieces, ∃ op edge, resolve t.listing.symbols pc x = some (op,edge) ∧
      l.boundary = ⟨pc,x.size,edge⟩ ∧ l.bytes = Fields.codec.write op) ∧
    t.Encodes (pc+x.size) xs

theorem encodes (ok : reads t.listing.symbols pc xs ls = true)
    (sub : ∀ l ∈ ls, l ∈ t.pieces) : Binary.Encodes t pc xs := by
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
          obtain ⟨⟨op,e⟩,hit,h⟩ := (Option.any_eq_true _ _).mp line
          exact ⟨⟨l,sub _ (.head _),op,e,hit,of_decide_eq_true h⟩,
            ih tail (fun _ mem => sub _ (.tail _ mem))⟩

theorem Binary.Encodes.slice {t : Binary} {before body after : Asm}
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

def assemble (base : Nat) (xs : Asm) : Option Binary := do
  let book ← listing base xs
  let ls ← decode base book.bytes
  guard (decide (ls.map Piece.boundary = book.expected) && reads book.symbols base xs ls)
  return ⟨⟨book,ls.filterMap Piece.line?⟩,ls⟩

structure Encoding (base : Nat) (xs : Asm) (t : Binary) : Prop where
  written : listing base xs = some t.listing
  read : decode base t.listing.bytes = some t.pieces
  part : Partition base t.listing.bytes t.pieces
  bytes : t.pieces.flatMap Piece.bytes = t.listing.bytes
  bounds : t.pieces.map Piece.boundary = t.listing.expected
  lines : t.lines = t.pieces.filterMap Piece.line?
  rows : t.Encodes base xs

theorem assembled (ok : assemble base xs = some t) : Encoding base xs t := by
  obtain ⟨_,out,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok
  · next valid =>
    cases ok
    obtain ⟨bounds,hit⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨out,read,(decoded read).1,(decoded read).2.1,of_decide_eq_true bounds,rfl,
      encodes hit (fun _ h => h)⟩
  · contradiction

end Oath.X64.Structural.Numeric
