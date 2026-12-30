import Oath.X64.LLVM.Fallback.Build

/- Small ledger controls use opaque byte strings for pairs and a
   constant digest. The compiled suite separately routes real links. -/
namespace Checks.X64Fallback
open Oath.Ground Oath.X64 Oath.X64.LLVM
open GroundGate (Key Route)
open GroundFallback
set_option backward.match.sparseCases false

def key (n : Nat) : Key :=
  let pair : GroundGate.Pair := ⟨[n],[n],[]⟩
  ⟨GroundGate.linux,[n],[27],[("src",[n])],["entry"],[⟨[n],[n],"entry",pair,pair⟩]⟩

def a := key 1
def b := {key 2 with profile := GroundGate.wasm}
def accepted := key 3
def declined := key 4
def refused := key 5

def demo : Ledger.Policy (List Nat) Nat Nat where
  driver := {
    source := fun k => k.installation != [5]
    fast := fun k file h => k.installation == [3] && file == [33] && h == 1
    emit := fun k => some (k.installation,7)
    structural := fun k file h => file == k.installation && h == 7 && file != [4] }
  offer := fun k => if k.profile = GroundGate.wasm then none else some ([33],1)
  digest := fun _ => [0]
  install := fun k r file => match r with
    | .llvm => file == [33] && k.installation == [3]
    | .structural => file == k.installation

def frozen := [[a,b],[accepted]]
def sent := [[a,b],[]]
def log : List (Ledger.Row (List Nat)) :=
  [⟨a,true,some ⟨.structural,[1],[0],[1]⟩⟩,⟨b,true,some ⟨.structural,[2],[0],[2]⟩⟩,
   ⟨accepted,true,some ⟨.llvm,[33],[0],[3]⟩⟩]

def ordering :=
  Ledger.deliver demo frozen sent log &&
  !decide (Ledger.Audit demo frozen [[a,a],[]] log) &&
  !decide (Ledger.Audit demo frozen [[b,a],[]] log) &&
  !decide (Ledger.Audit demo frozen [[a],[b]] log) &&
  !decide (Ledger.Audit demo frozen [[a,b]] log) &&
  !decide (Ledger.Audit demo frozen sent (log.take 2)) &&
  !decide (Ledger.Audit demo frozen sent log.reverse) &&
  !decide (Ledger.Audit demo frozen sent (log ++ log.take 1))

def failures :=
  let f := frozen ++ [[declined,refused]]
  let s := sent ++ [[declined]]
  let l := log ++ [⟨declined,true,none⟩,⟨refused,false,none⟩]
  decide (Ledger.Audit demo f s l) && !decide (Ledger.Complete l) &&
  !Ledger.deliver demo f s l && !Ledger.deliver demo [] [] [] &&
  !Ledger.deliver demo [[refused]] [[]] [⟨refused,false,none⟩]

def substitutions :=
  let changed := fun file digest contract =>
    decide (Ledger.Audit demo frozen sent
      (⟨a,true,some ⟨.structural,file,digest,contract⟩⟩ :: log.tail))
  !changed [2] [0] [1] && !changed [1] [1] [1] && !changed [1] [0] [2] &&
    !decide (Ledger.Audit demo [[a,a]] [[a,a]] (log.take 1 ++ log.take 1))

-- This covers every final byte, even in a region left opaque by the
-- validator, and any newly supplied receipt, contract or hint.
theorem changed {c : Fallback.Consumer} {st : Fallback.Stage}
    (selected : (Fallback.build c.source k offer).output = some (r,elf))
    (other : st.artifact.file ≠ elf) : Fallback.publish c k offer sentKeys st = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have hit := (Fallback.published ok).2.2.2.1
  exact other (Prod.mk.inj (Option.some.inj (hit.symm.trans selected))).2

theorem regenerated (failed : Fallback.fast k elf none = false) (index : Hint) :
    Fallback.fast k elf (some index) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨s,hit,_,_,corr⟩ := Fallback.fast_sound _ _ _ ok
  apply Bool.false_ne_true
  rw [← failed]
  refine (Option.any_eq_true ..).mpr ⟨s,hit,?_⟩
  rcases corr with ⟨_,check,_⟩ | ⟨_,check,_⟩ | ⟨_,check,_⟩
  · simp [LLVM.validate,check]
  · simp [Loops.validate,check]
  · simp [Calls.validate,check]

end Checks.X64Fallback
