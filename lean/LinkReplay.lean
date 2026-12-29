import Replay
import Oath.BIR.CheckedRoots

/- Split the independent validation of a combined graph into reductions
   for the library, each role pair and the equality. Every reduction starts
   from the actual v32 octets, without reifying a second program image. -/
namespace Replay
open Oath Oath.BIR Oath.BIR.Generic Oath.BIR.Generic.Recursion Oath.Segments

def checks (g : Graph) := libraries g && extensions (Graph.statements g)

def roles (c : Scalar.Bounded) (g : Graph) (i : Nat) (src : List Nat) :=
  (Side.recover src c.name 128).any fun a =>
    a.rootsAt c g (Graph.statements g) i

-- Use the stack reader for the large final statement.
def conclusion (m : Oath.Module) (i : Nat) : Option Term := do
  let d ← V31.nth m i
  guard d.definition.isNone
  stackTable i d.statement

theorem conclusion_eq (m : Oath.Module) (i : Nat) : conclusion m i = rootAt m i := by
  simp only [conclusion,rootAt,table_stack]

def substitution (c : Comparison) (g : Graph) (left right : List Nat) :=
  let m := Graph.statements g
  (Side.recover left c.left.name 128).any fun a =>
    (Side.recover right c.right.name 128).any fun b =>
      (a.recursive || b.recursive) &&
      decide (conclusion m (m.length-1) = some (Comparison.equality a.frozen b.frozen))

theorem validatePair {c : Comparison} {g : Graph} {i j : Nat}
    (layout : Comparison.roles g true = some (i,j)) (lib : checks g = true)
    (first : roles c.left g i left = true) (second : roles c.right g j right = true)
    (last : substitution c g left right = true) :
    validateRecursivePair c left right 128 g = true := by
  obtain ⟨a,da,first⟩ := (Option.any_eq_true ..).mp first
  obtain ⟨b,db,second⟩ := (Option.any_eq_true ..).mp second
  simp only [substitution,da,db,Option.any_some,conclusion_eq] at last
  obtain ⟨calls,root⟩ := Bool.and_eq_true_iff.mp last
  obtain ⟨libs,ext⟩ := Bool.and_eq_true_iff.mp lib
  simp only [validateRecursivePair,Comparison.validate,da,db,Option.any_some,layout,
    calls,libs,ext,first,second,root,Bool.and_true]

end Replay
