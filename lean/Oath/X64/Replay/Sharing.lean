import Oath.X64.LLVM.Fallback.Build
import Oath.Source.Scalar.Sharing
import Oath.Source.Linked

/- The native validator builds a second DAG, independent of the source
   validator's operands. Its word simplifier compares the two inputs of
   a binary operation, including independently allocated shared trees. -/
namespace Oath.X64.Replay
open Oath.Source.Sharing
open LLVM (Expr)
set_option backward.match.sparseCases false
variable {β : Type} [Subsingleton β]

private def confirm (x y : Expr) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ => inferInstance

private abbrev Finish (p : Prop) (β : Type) := Decidable p → Pairs Expr → β

private def both {p q r : Prop} (h : p ↔ q ∧ r) (finish : Finish p β)
    (right : Pairs Expr → Finish r β → β) : Finish q β :=
  fun d c => match d with
  | .isFalse ne => finish (.isFalse fun e => ne (h.mp e).1) c
  | .isTrue l => right c fun d t => match d with
    | .isFalse ne => finish (.isFalse fun e => ne (h.mp e).2) t
    | .isTrue r => finish (.isTrue (h.mpr ⟨l,r⟩)) t

private def compare (v w : Expr) (c : Pairs Expr) (done : Finish (v = w) β) : β :=
  reuse confirm v w c done fun finish =>
    match v,w with
    | .cut i a,.cut j x =>
      both (by rw [Expr.cut.injEq]) finish (compare a x) (decEq i j) c
    | .put i h a b,.put j k x y =>
      both (by rw [Expr.put.injEq, and_assoc]) finish (fun t next =>
        compare a x t (both Iff.rfl next (compare b y))) (inferInstance : Decidable (i = j ∧ h = k)) c
    | .bin op i a b,.bin u j x y =>
      both (by rw [Expr.bin.injEq, and_assoc]) finish (fun t next =>
        compare a x t (both Iff.rfl next (compare b y))) (inferInstance : Decidable (op = u ∧ i = j)) c
    | .fp f k i a b,.fp g l j x y =>
      both (by rw [Expr.fp.injEq, and_assoc, and_assoc]) finish (fun t next =>
        compare a x t (both Iff.rfl next (compare b y))) (inferInstance : Decidable (f = g ∧ k = l ∧ i = j)) c
    | _,_ => done inferInstance c
termination_by structural v

def sameExpr (v w : Expr) : Decidable (v = w) :=
  compare v w emptyPairs fun d _ => d

@[csimp] theorem sameExpr_eq : LLVM.instDecidableEqExpr = sameExpr := by
  funext v w
  exact Subsingleton.elim _ _

-- Specialize the existing validator through the scalar row reader so
-- that the compiler applies sameExpr_eq inside Expr.binary as well.
private def specialized : {f // f = LLVM.Fallback.fast} := by
  delta LLVM.Fallback.fast LLVM.Fallback.resolve LLVM.Fallback.checkedPair
    BIR.Generic.Batch.validate BIR.Generic.V31.decode LLVM.validate LLVM.check
    LLVM.sourceTree LLVM.Source.issue LLVM.Source.row LLVM.Source.bin LLVM.Expr.binary
  exact ⟨_,rfl⟩

def fastShared := specialized.val

@[csimp] theorem fast_shared : LLVM.Fallback.fast = fastShared := specialized.property.symm

end Oath.X64.Replay
