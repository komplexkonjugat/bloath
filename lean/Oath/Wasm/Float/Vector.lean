import Oath.Wasm.Float.Scalar
import Oath.Wasm.Float.Fold

/- A vector descriptor is in source lane order. Constructing it, moving
   it between slots and registers, and splatting do no arithmetic. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Simd Datum Paired Produced sliceWord)
open Heap (Atom)
set_option backward.match.sparseCases false

def vectorOp (d : Map) (t : Simd) : Simd.Op → Option Chunk
  | .move i _ => do return alias (.vec t.format (← d.vector t i))
  | .fromArray r => do return alias (.vec t.format (← d.cells t.format.width t.count r))
  | .splat r => do return alias (.vec t.format (List.replicate t.count (← d.arg t.format.width r)))
  | .binary k x y => do
    let xs ← d.vector t (.reg x)
    let ys ← d.vector t (.reg y)
    return lanes d.top (if 21 ≤ k then Item.array 1 else Item.vec t.format)
      (xs.zipWith (binary t.format k) ys) (laneFormat t.format k)
  | .select m x y => do
    let ms ← d.cells 1 t.count m
    let xs ← d.vector t (.reg x)
    let ys ← d.vector t (.reg y)
    return lanes d.top (.vec t.format) (selects ms xs ys) none
  | .reduceAdd x => do
    let a::as ← d.vector t (.reg x) | none
    return scalar d.top t.format.width (reduce t.format a as) (foldFormat t.format as)

def simd (d : Map) (t : Simd) (op : Simd.Op) : Option Chunk := do
  guard (t.valid op)
  vectorOp d t op

variable {d : Map} {c : Site} {ls : Locals} {s : BIR.Generic.State} {op : Simd.Op}
  {t : Simd} {q : Chunk} {f : FP} {a n k x y : Nat} {xs ys : List Nat}

theorem exact_vector {v u : Datum}
    (plain : ∀ tag x y, op = .binary tag x y → ¬ (16 ≤ tag ∧ tag ≤ 19))
    (other : ∀ x, op ≠ .reduceAdd x) : t.Choice op v u ↔ u = v :=
  ⟨fun h => (h.exact plain (fun x bad => False.elim (other x bad))).symm,
    fun eq => eq.symm ▸ Simd.Choice.same⟩

theorem arithmetic_vector {v : Datum} (ar : 16 ≤ k ∧ k ≤ 19) :
    t.Choice (.binary k x y) (.lanes t.format xs) v ↔
      ∃ ys, Paired (Produced t.format) xs ys ∧ v = .lanes t.format ys := by
  constructor
  · intro h
    cases h with
    | same =>
      refine ⟨xs,?_,rfl⟩
      induction xs with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (.inl rfl) ih
    | binary _ _ pairs => exact ⟨_,pairs,rfl⟩
  · rintro ⟨ys,pairs,rfl⟩; exact .binary rfl ar pairs

theorem produced_small (p : Paired (Produced f) xs ys) (small : ∀ z ∈ xs, z < 2^f.width) :
    ∀ z ∈ ys, z < 2^f.width := by
  induction p with
  | nil => intro _ h; contradiction
  | cons h _ ih =>
    intro z mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact chosen (small _ (.head _)) h
    · exact ih (fun z hz => small z (.tail _ hz)) z tail

theorem tabulate (xs : List Nat) : (List.range xs.length).map (sliceWord xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    exact congrArg (List.cons a) ih

theorem cap (f : FP) : f.width ≤ 64 := by cases f <;> decide

theorem simd_ok (h : Live d c ls s.frame.get) (low : simd d t op = some q)
    (ty : slots c d.top q.count) :
    ∃ v, t.eval s op = some v ∧ Computes c ls d.top q (t.Choice op v) := by
  obtain ⟨valid,low⟩ := guarded low
  cases op with
  | move i take =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨as,read,rep⟩ := h.vector get
    refine ⟨.lanes t.format as,Simd.move_iff.mpr ⟨valid,as,(Simd.read_iff.mp read).1,
      (Simd.read_iff.mp read).2,rfl⟩,alias_ok ⟨as,rfl,rep⟩ ?_⟩
    exact fun _ => exact_vector (fun _ _ _ e => nomatch e) (fun _ e => nomatch e)
  | fromArray r =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨as,read,words,rep⟩ := h.cells get
    refine ⟨.lanes t.format as,Simd.fromArray_iff.mpr ⟨valid,sliceWord as,?_⟩,
      alias_ok ⟨as,rfl,rep⟩ (fun _ => exact_vector (fun _ _ _ e => nomatch e) (fun _ e => nomatch e))⟩
    rw [← words.1,tabulate]
    exact ⟨read,⟨rfl,words.2⟩,rfl⟩
  | splat r =>
    obtain ⟨x,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨a,read,rep⟩ := h.arg get
    refine ⟨_,Simd.splat_iff.mpr ⟨valid,a,read,rfl⟩,
      alias_ok ⟨_,rfl,?_⟩ (fun _ => exact_vector (fun _ _ _ e => nomatch e) (fun _ e => nomatch e))⟩
    suffices ∀ n, Data c ls d.top t.format.width (List.replicate n x) (List.replicate n a) from this _
    intro n
    induction n with
    | zero => exact .nil
    | succ _ ih => exact .cons rep ih
  | binary k x y =>
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨as,left,va⟩ := h.vector l
    obtain ⟨bs,right,vb⟩ := h.vector r
    have tag : (16 ≤ k ∧ k ≤ 19) ∨ (21 ≤ k ∧ k ≤ 26) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
    have runs := binary_lanes va vb tag
    have words := Simd.binary_words t.format k (Simd.read_iff.mp left).2.1 (Simd.read_iff.mp right).2.1
    refine ⟨_,Simd.binary_iff.mpr ⟨valid,as,bs,left,right,rfl⟩,?_⟩
    rcases tag with ar|cmp
    · have lo := Nat.not_le_of_lt (Nat.lt_of_le_of_lt ar.2 (by decide : 19 < 21))
      simp only [laneResult,ite_eq_right lo] at runs words ⊢
      exact lanes_ok (mk := Datum.lanes t.format) ty runs (cap t.format)
        (fun _ p => produced_small p words.2) (fun _ _ _ _ p => ⟨_,rfl,p⟩)
        (fun _ => arithmetic_vector ar)
    · simp only [laneResult,ite_eq_left cmp.1] at runs words ⊢
      refine lanes_ok (mk := Simd.mask) ty runs (by decide : 1 ≤ 64) ?_
        (fun _ _ _ _ p => ⟨_,rfl,p⟩) ?_
      · intro zs p; rw [← paired_eq.mp p]; exact words.2
      · intro v
        rw [exact_vector]
        · simp only [paired_eq,exists_eq_left']
        · intro _ _ _ eq ar
          cases eq
          exact Nat.not_le_of_lt (by decide : 19 < 21) (Nat.le_trans cmp.1 ar.2)
        · intro _ eq; contradiction
  | select m x y =>
    obtain ⟨_,mask,more⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨zs,read,words,maskData⟩ := h.cells mask
    obtain ⟨as,left,va⟩ := h.vector l
    obtain ⟨bs,right,vb⟩ := h.vector r
    have small := Simd.select_words words (Simd.read_iff.mp left).2 (Simd.read_iff.mp right).2
    refine ⟨_,Simd.select_iff.mpr ⟨valid,zs,as,bs,(Simd.mask_roundtrip words read).1,left,right,rfl⟩,
      lanes_ok (mk := Datum.lanes t.format) ty (select_lanes maskData va vb) (cap t.format) ?_
        (fun _ _ _ _ p => ⟨_,rfl,p⟩) ?_⟩
    · intro zs p; rw [← paired_eq.mp p]; exact small.2
    · intro v
      rw [exact_vector (op := .select m x y) (fun _ _ _ e => nomatch e) (fun _ e => nomatch e)]
      simp only [paired_eq,exists_eq_left']
  | reduceAdd x =>
    obtain ⟨xs,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases xs with
    | nil => contradiction
    | cons hd tl =>
      cases eq
      obtain ⟨_,read,rep⟩ := h.vector get
      cases rep with
      | @cons _ a _ as head tail =>
        have ok : t.eval s (.reduceAdd x) = some (.word (as.foldl (t.format.binary 16) a)) :=
          Simd.reduce_iff.mpr ⟨valid,a,as,read,rfl⟩
        refine ⟨_,ok,scalar_ok ty (reduction head tail) (cap t.format) ?_ ?_⟩
        · intro z hz
          exact chosen (Simd.reduce_order _ head.2 as).2 (hz.imp_right And.right)
        · intro v
          have len := (Simd.read_iff.mp read).2.1
          constructor
          · intro choice
            obtain ⟨z,rfl,_⟩ := Simd.Choice.typed ok choice
            refine ⟨z,?_,rfl⟩
            unfold Sum
            rw [len]; exact Simd.Choice.reduce.mp choice
          · rintro ⟨z,hz,rfl⟩
            apply Simd.Choice.reduce.mpr
            rw [← len]; exact hz

end Oath.Wasm.Structural.Float
