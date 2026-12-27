import Oath.BIR.Generic.Arrays
import Oath.BIR.Slice

/- The old machines use sparse matches and List's optional indexing.
   Quantify over their constructor equations so the proofs also apply
   to any implementation with those equations. Audit.lean checks the
   equations against memoryStep, Slice.load and Slice.access themselves.
   Only the legacy side of the comparison supplies these operations. -/
namespace Oath.BIR.Generic.Legacy
set_option backward.match.sparseCases false

-- A common observation names the exact writes on both stacks, or the
-- same failure and origin, even when the bounds annotation was false.
inductive SameStep (old : BIR.State) (s : State) (m : Memory) :
    Move → Packets.Op (.run s) → Prop where
  | word (d v : Nat) : SameStep old s m (.more (old.write (.reg d) (.word v)))
      (.tick (.run (write s d v)) m)
  | bytes (dst : Loc) (n : Nat) (a : Nat → Nat) :
      SameStep old s m (.more (old.write dst (.bytes n a)))
        (.tick (.run (s.write dst (.owned 8 n a))) m)
  | gap (o : Origin) : SameStep old s m (.stop (.proofGap o)) (finish s m (.proofGap o))
  | trap (o : Origin) : SameStep old s m (.stop (.trap .bounds o)) (finish s m (.trap 3 o))

def bound (n i : Nat) (b : Bounds) (o : Origin) (next : Move) : Move :=
  if !(permits i b) then .stop (.proofGap o)
  else if i < n then next
  else if b = .proved then .stop (.proofGap o) else .stop (.trap .bounds o)

structure ArrayRules (step : BIR.State → BIR.Memory → Move) : Prop where
  fill : ∀ s d n r v, s.frame.get (.reg r) = some (.word v) →
    step s (.fill d n r) = .more (s.write (.reg d) (.bytes n fun _ => v))
  load : ∀ s d slot r b o n a i,
    s.frame.get (.slot slot) = some (.bytes n a) → s.frame.get (.reg r) = some (.word i) →
    step s (.load d slot r b o) = bound n i b o (.more (s.write (.reg d) (.word (a i))))
  store : ∀ s slot r src b o n a i v,
    s.frame.get (.slot slot) = some (.bytes n a) → s.frame.get (.reg r) = some (.word i) →
    s.frame.get (.reg src) = some (.word v) → step s (.store slot r src b o) =
      bound n i b o (.more (s.write (.slot slot) (.bytes n (storeByte a i v))))

theorem index_step (next : SameStep old s m result (.tick (.run t) m))
    (n i : Nat) (b : Bounds) (o : Origin) :
    SameStep old s m (bound n i b o result) (accessResult s m o n i b t) := by
  unfold bound accessResult indexCase
  cases permits i b
  · exact .gap o
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    split
    · exact next
    · split
      · exact .gap o
      · exact .trap o

variable {step : BIR.State → BIR.Memory → Move}

theorem fill (rules : ArrayRules step) {old : BIR.State}
    (read : old.frame.get (.reg src) = some (.word v))
    (value : operand s 8 src = some v) (size : n < 2^64)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    SameStep old s m (step old (.fill d n src)) (execute p mode s m {action := .fill d n src 8}) := by
  rw [rules.fill _ _ _ _ _ read,(fill_step value size p mode m d).1]
  exact .bytes ..

theorem load (rules : ArrayRules step) {old : BIR.State} {s : State}
    (array : old.frame.get (.slot slot) = some (.bytes n a))
    (read : old.frame.get (.reg r) = some (.word i))
    (live : s.frame.get (.slot slot) = some (.owned 8 n a))
    (size : n < 2^64) (ix : operand s 64 r = some i) (raw : i < n → a i < 2^8)
    (m : Memory) (d : Nat) (o : Origin) (b : Bounds) :
    SameStep old s m (step old (.load d slot r b o)) (checked s m o (.load d slot r ⟨8,.owned n⟩) b) := by
  rw [rules.load _ _ _ _ _ _ _ _ _ array read,load_step (owned_view live size m) ix raw]
  exact index_step (.word d (a i)) n i b o

theorem store (rules : ArrayRules step) {old : BIR.State} {s : State}
    (array : old.frame.get (.slot slot) = some (.bytes n a))
    (read : old.frame.get (.reg r) = some (.word i))
    (source : old.frame.get (.reg src) = some (.word v))
    (live : s.frame.get (.slot slot) = some (.owned 8 n a))
    (size : n < 2^64) (ix : operand s 64 r = some i) (value : operand s 8 src = some v)
    (m : Memory) (o : Origin) (b : Bounds) :
    SameStep old s m (step old (.store slot r src b o))
      (checked s m o (.store slot r src ⟨8,.owned n⟩) b) := by
  rw [rules.store _ _ _ _ _ _ _ _ _ _ array read source,(store_step live size ix value m o b).2]
  exact index_step (.bytes (.slot slot) n (storeByte a i v)) n i b o

def readMove (f : Frame Value) (d : Nat) (o : Origin) : Slice.ReadResult → Move
  | .word v => .more (.top (f.write (.reg d) (.word v)))
  | .badMaximum | .badProof => .stop (.proofGap o)
  | .outOfBounds => .stop (.trap .bounds o)

structure SliceRules (get : List Nat → Nat → Option Nat)
    (read : List Nat → Nat → Bounds → Slice.ReadResult)
    (access : Slice.Image → Slice.Views → Frame Value → Access → Move) : Prop where
  nil : ∀ i, get [] i = none
  head : ∀ x xs, get (x::xs) 0 = some x
  tail : ∀ x xs i, get (x::xs) (i+1) = get xs i
  load : ∀ xs i b, read xs i b =
    if permits i b then
      match get xs i with
      | some v => .word v
      | none => if b = .proved then .badProof else .outOfBounds
    else .badMaximum
  length : ∀ p xs f d slot, access p xs f (.length d slot) =
    .more (.top (f.write (.reg d) (.word (xs slot).length)))
  index : ∀ p xs f d slot r b o i, f.get (.reg r) = some (.word i) →
    access p xs f (.index d slot r b o) = readMove f d o (read (xs slot) i b)

variable {get : List Nat → Nat → Option Nat} {read : List Nat → Nat → Bounds → Slice.ReadResult}
  {access : Slice.Image → Slice.Views → Frame Value → Access → Move}

theorem slice_load (rules : SliceRules get read access) (xs : List Nat) (i : Nat) (b : Bounds) :
    read xs i b = indexCase xs.length i b (.word (sliceWord xs i)) .badMaximum .badProof .outOfBounds := by
  have lookup : get xs i = Wire.itemAt xs i := by
    induction xs generalizing i with
    | nil => exact rules.nil i
    | cons x xs ih =>
      cases i with
      | zero => exact rules.head x xs
      | succ i => exact (rules.tail x xs i).trans (ih i)
  rw [rules.load,lookup,slice_lookup]
  by_cases h : i < xs.length <;> simp [indexCase,h]

theorem slice_length (rules : SliceRules get read access) {s : State} {xs : Slice.Views}
    (live : s.frame.get (.slot slot) = some (.slice 32 (xs slot)))
    (extent : e = none ∨ e = some (xs slot).length) (size : (xs slot).length < 2^64)
    (image : Slice.Image) (f : Frame Value) (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    SameStep (.top f) s m (access image xs f (.length d slot))
      (execute p mode s m {action := .length d slot (some ⟨32,.slice e⟩)}) := by
  rw [rules.length,(length_step (slice_view live extent size m) p mode d).1]
  exact .word d (xs slot).length

theorem slice_index (rules : SliceRules get read access) {s : State} {xs : Slice.Views}
    {f : Frame Value} (source : f.get (.reg r) = some (.word i))
    (live : s.frame.get (.slot slot) = some (.slice 32 (xs slot)))
    (extent : e = none ∨ e = some (xs slot).length) (size : (xs slot).length < 2^64)
    (ix : operand s 64 r = some i) (raw : i < (xs slot).length → sliceWord (xs slot) i < 2^32)
    (image : Slice.Image) (m : Memory) (d : Nat) (o : Origin) (b : Bounds) :
    SameStep (.top f) s m (access image xs f (.index d slot r b o))
      (checked s m o (.load d slot r ⟨32,.slice e⟩) b) := by
  rw [rules.index _ _ _ _ _ _ _ _ _ source,slice_load rules,
    load_step (slice_view live extent size m) ix raw]
  unfold accessResult indexCase
  split
  · split
    · exact .word d (sliceWord (xs slot) i)
    · split
      · exact .gap o
      · exact .trap o
  · exact .gap o

end Oath.BIR.Generic.Legacy
