import Oath.Ground.Gate

namespace Oath.Ground.GroundGate

-- A zero-offset load receives the same raw address on both calls. The
-- view length is present in the source and erased from the raw code.
namespace HiddenLowering

def lower (_length : Nat) : Bytes := [0x20,0,0x28,2,0]

def read (length word : Nat) : Option Nat := if 0 < length then some word else none

theorem erased (word : Nat) :
    lower 1 = lower 0 ∧ read 1 word = some word ∧ read 0 word ≠ some word :=
  ⟨rfl,rfl,fun e => nomatch e⟩

def pin (k : Key) (n : Nat) : Key := { k with sources := ("length",[n]) :: k.sources }

theorem distinct (k : Key) : pin k 0 ≠ pin k 1 := by
  intro h
  have rows := congrArg Key.sources h
  exact Nat.zero_ne_one (List.cons.inj (congrArg Prod.snd (List.cons.inj rows).1)).1

end HiddenLowering

namespace HiddenSidecar
open HiddenLowering

-- An arbitrary witness supplied for the longer source can also be
-- supplied for the shorter one. No sound raw-only checker can use it
-- to conclude that this operation is in bounds.
theorem uniform (check : Bytes → H → Bool) (word : Nat)
    (sound : ∀ n h, check (lower n) h = true → read n word = some word)
    (hint : H) : check (lower 1) hint = false :=
  Bool.eq_false_iff.mpr fun ok => (erased word).2.2 (sound 0 hint ok)

end HiddenSidecar
end Oath.Ground.GroundGate
