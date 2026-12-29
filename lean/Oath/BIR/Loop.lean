import Oath.BIR.LoopLibrary

namespace Oath.BIR.Loop
open Term

private abbrev lift3 (t : Term) := shift 1 (shift 1 (shift 1 t))

private def rollStep (A f : Term) :=
  lam N (lam (shift 1 A ⇒' glob 91) (lam (shift 1 (shift 1 A)) (lift3 f ⋆ ♯0 ⋆ ♯1)))

def roll (A f : Term) (k : Nat) :=
  inductionN (shift 1 A ⇒' glob 91) (lam A (glob 97)) (rollStep A f) (numeral k)

theorem unroll (A f z : Term) (n : Nat) :
    Conv D (roll A f (n+1) ⋆ z) (f ⋆ z ⋆ roll A f n) := by
  have undo : sub (pushMany [z,roll A f n,numeral n]) (lift3 f) = f := by
    simp only [lift3,shift,sub_rename]
    exact sub_var _
  have e : Conv D (roll A f (n+1)) (rollStep A f ⋆ numeral n ⋆ roll A f n) := .root .ns
  refine (e.fn z).trans ((three (Red.refl (a := rollStep A f)) _ _ _).conv.trans ?_)
  simp only [sub,undo]
  exact .refl _

end Oath.BIR.Loop
