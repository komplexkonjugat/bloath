import Oath.X64.SharedPlan
import Oath.X64.SharedImage

/- The reader receives only the selected module and an untrusted file.
   Reconstruct labels from source instruction sizes; decode the actual
   body span, including unreachable instructions. Check the entire file
   envelope (including padding, service stubs and GOT initializers). -/
namespace Oath.X64.Structural.DSO
open Oath.BIR.Generic
open Numeric (Piece Binary)
set_option backward.match.sparseCases false

def extent (xs : Asm) := (xs.map Part.size).sum

def checkStream (table : Labels) (xs : Asm) (code : Octets) :=
  (Numeric.walk bodyPC code code.length).any fun ls =>
    ls.all (target ls) && Numeric.reads table bodyPC xs ls

def validate (m : V31.Module) (elf : Bytes) :=
  m.linked && decide (m.target = BIR.Opt.Release.Platform.linux.name) &&
  (plan m).any fun p => p.supports && p.fits m && p.symbols.any fun table =>
    let code := (elf.extract 0x2000 (0x2000+extent p.asm)).toList
    (decodeElf elf name).isSome && (decodeElf elf lastName).isSome &&
      decide (elf = serialize code p.pool) && checkStream table p.asm code

def ValidatorAccepts (m : V31.Module) (elf : Bytes) : Prop := validate m elf = true
instance (m : V31.Module) (elf : Bytes) : Decidable (ValidatorAccepts m elf) := by
  unfold ValidatorAccepts; infer_instance

variable {p : Plan} {m : V31.Module} {t : Binary} {elf : Bytes} {table : Labels}

theorem read_size (ok : Numeric.reads table pc xs ls = true) :
    (ls.flatMap Piece.bytes).length = extent xs := by
  induction xs generalizing pc ls with
  | nil => cases ls <;> first | rfl | contradiction
  | cons x xs ih =>
    cases x with
    | mark key =>
      rw [extent,List.map_cons,List.sum_cons,show (Part.mark key).size = 0 by rfl,Nat.zero_add]
      exact ih (Bool.and_eq_true_iff.mp ok).2
    | fixed | rel =>
      all_goals
        cases ls with
        | nil => contradiction
        | cons l ls =>
          obtain ⟨hit,tail⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨⟨_,_⟩,_,eq⟩ := (Option.any_eq_true ..).mp hit
          have size : l.bytes.length = l.boundary.length := by cases l <;> rfl
          rw [List.flatMap_cons,List.length_append,size,(of_decide_eq_true eq).1,ih tail]
          simp only [extent,List.map_cons,List.sum_cons]

theorem read_unique (a : Numeric.reads table pc xs ls = true)
    (b : Numeric.reads table pc xs rs = true) :
    ls.flatMap Piece.bytes = rs.flatMap Piece.bytes := by
  induction xs generalizing pc ls rs with
  | nil => cases ls <;> cases rs <;> first | rfl | contradiction
  | cons x xs ih =>
    cases x with
    | mark => exact ih (Bool.and_eq_true_iff.mp a).2 (Bool.and_eq_true_iff.mp b).2
    | fixed | rel =>
      all_goals
        cases ls <;> cases rs <;> try contradiction
        obtain ⟨left,as⟩ := Bool.and_eq_true_iff.mp a
        obtain ⟨right,bs⟩ := Bool.and_eq_true_iff.mp b
        obtain ⟨⟨_,_⟩,l,eq⟩ := (Option.any_eq_true ..).mp left
        obtain ⟨⟨_,_⟩,r,same⟩ := (Option.any_eq_true ..).mp right
        cases Option.some.inj (l.symm.trans r)
        rw [List.flatMap_cons,List.flatMap_cons,(of_decide_eq_true eq).2,
          (of_decide_eq_true same).2,ih as bs]

theorem stream_unique (a : checkStream table xs code = true)
    (b : checkStream table xs other = true) : code = other := by
  obtain ⟨_,l,x⟩ := (Option.any_eq_true ..).mp a
  obtain ⟨_,r,y⟩ := (Option.any_eq_true ..).mp b
  rw [← (Numeric.partitioned l).bytes,← (Numeric.partitioned r).bytes]
  exact read_unique (Bool.and_eq_true_iff.mp x).2 (Bool.and_eq_true_iff.mp y).2

structure Compiled (m : V31.Module) (p : Plan) (t : Binary) : Prop where
  linked : m.linked = true
  platform : m.target = BIR.Opt.Release.Platform.linux.name
  selected : plan m = some p
  support : p.supports = true
  bounds : p.fits m = true
  labels : p.symbols = some t.listing.symbols
  entry : address t.listing.symbols (.entry m.entry) = some bodyPC
  encoding : Linked p.asm t
  size : t.listing.bytes.length = extent p.asm
  capacity : t.listing.bytes.length ≤ bodySize
  pool : p.pool.length ≤ poolSize
  source : p.program.code = (DSO.selected m).image.code
  binding : p.program.entry = m.entry ∧ p.entry.id = m.entry ∧
    m.names.lookup m.entry = some p.entry.symbol ∧ p.entry.symbol ≠ []

theorem compiled (ok : compile m = some (p,t)) : Compiled m p t := by
  simp only [compile,guard] at ok
  split at ok <;> try contradiction
  next env =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,selected,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    next valid =>
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,buildEq,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      obtain ⟨link,arch⟩ := Bool.and_eq_true_iff.mp env
      obtain ⟨support,fit⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨_,h,enc,cap,addr⟩ := assemble_total fit
      cases Option.some.inj (h.symm.trans buildEq)
      obtain ⟨id,key,name,ne,src,room⟩ :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fit).1).1
      obtain ⟨_,syms,code⟩ := Option.bind_eq_some_iff.mp buildEq
      obtain ⟨_,ops,code⟩ := Option.bind_eq_some_iff.mp code
      cases code
      exact ⟨link,of_decide_eq_true arch,selected,support,fit,syms,addr,enc,
        read_size (placed ops).1,cap,room,src,id,key,name,ne⟩

theorem accepts_output (c : Compiled m p t) :
    ValidatorAccepts m (serialize t.listing.bytes p.pool) := by
  obtain ⟨main,getter⟩ := roundtrip c.capacity c.pool
  have slice := (spans c.capacity c.pool).2.2.1
  rw [c.size] at slice
  unfold ValidatorAccepts validate
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨c.linked,decide_eq_true c.platform⟩,
    (Option.any_eq_true ..).mpr ⟨_,c.selected,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨c.support,c.bounds⟩,(Option.any_eq_true ..).mpr ⟨_,c.labels,?_⟩⟩⟩⟩
  dsimp only
  rw [slice,main,getter,decide_eq_true (Eq.refl _)]
  exact c.encoding.accepted

theorem validation_iff : ValidatorAccepts m elf ↔ emitElf m = some elf := by
  constructor
  · intro ok
    obtain ⟨env,found⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,h,checks⟩ := (Option.any_eq_true ..).mp found
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨table,syms,both⟩ := (Option.any_eq_true ..).mp rest
    obtain ⟨header,stream⟩ := Bool.and_eq_true_iff.mp both
    have same := of_decide_eq_true (Bool.and_eq_true_iff.mp header).2
    obtain ⟨support,fit⟩ := Bool.and_eq_true_iff.mp valid
    have wf : WellFormed m :=
      Bool.and_eq_true_iff.mpr ⟨env,by rw [h]; exact fit⟩
    obtain ⟨q,t,code⟩ := compile_total ((Option.any_eq_true ..).mpr ⟨_,h,support⟩) wf
    have c := compiled code
    cases Option.some.inj (h.symm.trans c.selected)
    cases Option.some.inj (syms.symm.trans c.labels)
    rw [stream_unique stream c.encoding.accepted] at same
    rw [emitElf,code,same]
    rfl
  · intro ok
    obtain ⟨⟨p,t⟩,code,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact accepts_output (compiled code)

theorem exact_domain : (emitElf m).isSome = true ↔ Supported m ∧ WellFormed m := by
  constructor
  · intro ok
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨⟨_,_⟩,h,_⟩ := Option.bind_eq_some_iff.mp ok
    have c := compiled h
    exact ⟨(Option.any_eq_true ..).mpr ⟨_,c.selected,c.support⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨c.linked,decide_eq_true c.platform⟩,
        by rw [c.selected]; exact c.bounds⟩⟩
  · rintro ⟨s,wf⟩
    obtain ⟨_,_,code⟩ := compile_total s wf
    rw [emitElf,code]; rfl

theorem changed (ok : emitElf m = some elf) (ne : other ≠ elf) : ¬ ValidatorAccepts m other :=
  fun accepted => ne (Option.some.inj ((validation_iff.mp accepted).symm.trans ok))

theorem byte_change (ok : emitElf m = some elf) (pos : i < elf.size) (ne : b ≠ elf[i]) :
    ¬ ValidatorAccepts m (elf.set i b) := by
  apply changed ok
  intro same
  apply ne
  have h := congrArg (fun a : Bytes => a[i]?) same
  simpa only [Array.getElem?_set_self,getElem?_pos elf i pos,Option.some.injEq] using h

end Oath.X64.Structural.DSO
