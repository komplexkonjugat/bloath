import Oath.BIR.Generic.Aggregates

/- The pair fragment used by split, bisect and countdown. As with the
   array rules, the kernel checks the two legacy equations against the
   actual fetch and step functions in Audit.lean. -/
namespace Oath.BIR.Generic.Legacy
set_option backward.match.sparseCases false

structure PairRules (read : BIR.State → Option Instr) (next : BIR.State → Move) : Prop where
  tuple : ∀ s d x y a b, read s = some (.tuple d x y) →
    s.frame.get (.reg x) = some (.word a) → s.frame.get (.reg y) = some (.word b) →
    next s = .more (s.write (.reg d) (.pair a b))
  project : ∀ s d slot high a b, read s = some (.project d slot high) →
    s.frame.get (.slot slot) = some (.pair a b) →
    next s = .more (s.write (.reg d) (.word (if high then b else a)))

variable {read : BIR.State → Option Instr} {next : BIR.State → Move}
  {old : BIR.State} {s : State}

theorem pair_make (rules : PairRules read next) (op : read old = some (.tuple d x y))
    (left : old.frame.get (.reg x) = some (.word a)) (right : old.frame.get (.reg y) = some (.word b))
    (first : s.frame.get (.reg x) = some (.word a)) (second : s.frame.get (.reg y) = some (.word b))
    (p : Code) (mode : Mode) (m : Memory) :
    next old = .more (old.write (.reg d) (.pair a b)) ∧
      execute p mode s m {action := .make d .tuple [x,y]} =
        .tick (.run (s.write (.reg d) (.tuple [.word a,.word b]))) m := by
  have ready : gather s [x,y] = some [.word a,.word b] := by
    simp [gather,List.mapM_cons,first,second]
  exact ⟨rules.tuple _ _ _ _ _ _ op left right,(read_after_make ready .tuple d p mode m).1⟩

theorem pair_project (rules : PairRules read next) (op : read old = some (.project d slot high))
    (pair : old.frame.get (.slot slot) = some (.pair a b))
    (tuple : s.frame.get (.slot slot) = some (.tuple [.word a,.word b]))
    (p : Code) (mode : Mode) (m : Memory) :
    let value := if high then b else a
    next old = .more (old.write (.reg d) (.word value)) ∧
      execute p mode s m {action := .extract d (.slot slot) [(.tuple,high.toNat)]} =
        .tick (.run (write s d value)) m := by
  refine ⟨rules.project _ _ _ _ _ _ op pair,?_⟩
  cases high <;> simp [execute,projectField,tuple,Datum.readPath,Form.unpack,Wire.itemAt,write]

end Oath.BIR.Generic.Legacy
