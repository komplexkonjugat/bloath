import Oath.BIR.Generic.Arrays
import Oath.BIR.Machine

/- The old machines use sparse matches and List's optional indexing.
   Quantify over their constructor equations so the proofs also apply
   to any implementation with those equations. Audit.lean checks the
   equations against memoryStep itself.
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

end Oath.BIR.Generic.Legacy
