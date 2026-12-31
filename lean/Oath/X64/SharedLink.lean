import Oath.X64.SharedObject

/- A total writer on representable layouts. Check an instruction in
   isolation, before concatenation. In particular neither decoding a
   stream nor running it is a premise of the assembly theorem. -/
namespace Oath.X64.Structural.DSO
open Numeric (Piece Binary)
set_option backward.match.sparseCases false
variable {table : Labels}

deriving instance DecidableEq for Bits, Header, Fields

def representable (x : Fields) : Decidable (Fields.codec.valid x) := by
  dsimp only [Fields.codec,Codec.seq,Codec.parts,Header.codec,Bits.codec,Codec.word,Codec.leader]
  infer_instance

def legal (pc : Nat) (op : Fields) : Option Piece := do
  letI := representable op
  if valid : Fields.codec.valid op then
    let n := (Fields.codec.write op).length
    if size : 1 ≤ n ∧ n ≤ 15 then
      match op.interpret.attach with
      | some ⟨sem,eq⟩ =>
        let i : Inst := ⟨op,sem,valid,eq,size⟩
        return .line ⟨pc,i,← i.edge pc⟩
      | none => return .extra pc (← Numeric.special op)
    else none
  else none

def form (table : Labels) (pc : Nat) (x : Part) : Option Piece := do
  let (op,edge) ← resolve table pc x
  let l ← legal pc op
  guard (l.boundary = ⟨pc,x.size,edge⟩ ∧ pc+x.size < 2^64)
  return l

def place (table : Labels) (pc : Nat) : Asm → Option (List Piece)
  | [] => some []
  | .mark k::xs => do
    guard (address table k = some pc)
    place table pc xs
  | x::xs => do return (← form table pc x) :: (← place table (pc+x.size) xs)

def target (ls : List Piece) (l : Piece) :=
  Numeric.localEdge ls l || match l.boundary.edge with
    | .call dest => (imports.service dest).isSome
    | _ => false

def object (table : Labels) (ls : List Piece) : Binary :=
  ⟨⟨⟨table,ls.flatMap Piece.bytes,ls.map Piece.boundary⟩,ls.filterMap Piece.line?⟩,ls⟩

theorem legal_bytes (ok : legal pc op = some l) :
    l.bytes = Fields.codec.write op ∧
      match l with
      | .line line => line.pc = pc ∧ line.inst.edge pc = some line.edge
      | .extra start _ => start = pc := by
  simp only [legal] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · obtain ⟨_,edge,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨rfl,rfl,edge⟩
  · obtain ⟨_,which,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨(Numeric.special_exact which).symm,rfl⟩

theorem formed (h : form table pc x = some l) :
    (resolve table pc x).any (fun (op,edge) =>
       decide (l.boundary = ⟨pc,x.size,edge⟩ ∧ l.bytes = Fields.codec.write op)) = true ∧
    ∀ {xs ls}, Numeric.Partition (pc+x.size) xs ls →
      Numeric.Partition pc (l.bytes ++ xs) (l::ls) := by
  obtain ⟨⟨op,e⟩,get,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨piece,read,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h
  · next valid =>
    cases h
    obtain ⟨bytes,atPC⟩ := legal_bytes read
    obtain ⟨bounds,hi⟩ := valid
    refine ⟨(Option.any_eq_true ..).mpr ⟨_,get,decide_eq_true ⟨bounds,bytes⟩⟩,?_⟩
    intro xs ls rest
    cases l with
    | line line =>
      have size : line.inst.length = x.size := congrArg Boundary.length bounds
      obtain ⟨rfl,edge⟩ := atPC
      rw [← size] at rest hi
      exact .line hi edge rest
    | extra start special =>
      have size : special.bytes.length = x.size := congrArg Boundary.length bounds
      change start = pc at atPC
      cases atPC
      rw [← size] at rest hi
      exact .extra hi rest
  · contradiction

theorem placed (ok : place table pc xs = some ls) :
    Numeric.reads table pc xs ls = true ∧ Numeric.Partition pc (ls.flatMap Piece.bytes) ls := by
  induction xs generalizing pc ls with
  | nil => cases ok; exact ⟨rfl,.nil⟩
  | cons x xs ih =>
    cases x with
    | mark k =>
      simp only [place,guard] at ok
      split at ok
      · next eq =>
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
        exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true eq,(ih tail).1⟩,(ih tail).2⟩
      · contradiction
    | fixed | rel =>
      all_goals
        simp only [place] at ok
        obtain ⟨l,head,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨ls,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
        cases ok
        rw [List.flatMap_cons]
        exact ⟨Bool.and_eq_true_iff.mpr ⟨(formed head).1,(ih tail).1⟩,(formed head).2 (ih tail).2⟩

private theorem extra (op : Numeric.Special) (rest : Octets) :
    readInst (op.bytes ++ rest) = none := by
  obtain ⟨valid,_,no,_⟩ := Numeric.special_roundtrip op
  have hit := Fields.codec.roundTrip op.field valid rest
  have attach := (Option.attach_eq_some_iff (x := ⟨_,hit⟩)).mpr hit
  rw [readInst,Numeric.Special.bytes,attach]
  simp only [bind,Option.bind]
  cases h : op.field.interpret.attach with
  | none => rfl
  | some x => rw [Option.attach_eq_none_iff.mpr no] at h; contradiction

private theorem nonempty (le : 1 ≤ xs.length) (ys : Octets) : (xs ++ ys).isEmpty = false := by
  cases xs with
  | nil => contradiction
  | cons => rfl

theorem reparse (part : Numeric.Partition pc xs ls) (le : xs.length ≤ fuel) :
    Numeric.walk pc xs fuel = some ls := by
  induction part generalizing fuel with
  | nil => cases fuel <;> rfl
  | @line rest _ l endOk edge _ ih =>
    rw [List.length_append] at le
    have room := Nat.le_trans (Nat.add_le_add_right l.inst.size.1 rest.length) le
    rw [Nat.one_add] at room
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [Numeric.walk,nonempty (xs := encode l.inst) l.inst.size.1,ite_eq_right Bool.false_ne_true,readInst_encode]
      simp only [guard,ite_eq_left endOk,bind,Option.bind,edge,ih (Nat.le_of_succ_le_succ room)]
      rfl
  | @extra pc rest ls op endOk _ ih =>
    obtain ⟨valid,which,_,pos,_⟩ := Numeric.special_roundtrip op
    rw [List.length_append] at le
    have room := Nat.le_trans (Nat.add_le_add_right pos rest.length) le
    rw [Nat.one_add] at room
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [Numeric.walk,nonempty pos,ite_eq_right Bool.false_ne_true,extra]
      have hit : Fields.codec.read (op.bytes ++ rest) = some (op.field,rest) :=
        Fields.codec.roundTrip _ valid _
      simp only [hit,bind,Option.bind,which,guard,ite_eq_left endOk,ih (Nat.le_of_succ_le_succ room)]
      rfl

def accepts (t : Binary) (xs : Asm) :=
  (Numeric.walk bodyPC t.listing.bytes t.listing.bytes.length).any fun ls =>
    ls.all (target ls) && Numeric.reads t.listing.symbols bodyPC xs ls

structure Linked (xs : Asm) (t : Binary) : Prop where
  partition : Numeric.Partition bodyPC t.listing.bytes t.pieces
  decode : Numeric.walk bodyPC t.listing.bytes t.listing.bytes.length = some t.pieces
  encode : t.pieces.flatMap Piece.bytes = t.listing.bytes
  symbols : t.Encodes bodyPC xs
  edges : ∀ l ∈ t.pieces, target t.pieces l = true
  accepted : accepts t xs = true

theorem linked (hit : place table bodyPC xs = some ls) (edges : ls.all (target ls) = true) :
    Linked xs (object table ls) := by
  obtain ⟨read,part⟩ := placed hit
  have dec := reparse part (Nat.le_refl _)
  exact ⟨part,dec,rfl,Numeric.encodes read (fun _ x => x),List.all_eq_true.mp edges,
    (Option.any_eq_true ..).mpr ⟨_,dec,Bool.and_eq_true_iff.mpr ⟨edges,read⟩⟩⟩

end Oath.X64.Structural.DSO
