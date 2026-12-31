import OathKernel.Interaction
import OathKernel.Tree

namespace OathKernel

set_option backward.match.sparseCases false

def highBit : Tree := .fork .nil .nil
def flag (x : Tree) := x.select .nil highBit
def negateBit (x : Tree) := x.select highBit .nil
def xorSelf (x : Tree) := x.select (flag x) (negateBit x)

def addTurn (p : Tree) : Tree :=
  let x := p.left.left
  let q := p.right.right
  let t := xorSelf x
  let total := t.select q.left (negateBit q.left)
  let carry := t.select (x.select .nil (flag x)) q.left
  .fork carry (.fork total q.right)

def wireTurn (p : Tree) : Tree :=
  let q := p.right.right
  .fork (flag p.left.left) (.fork q.left q.right)

def ripple (x : Tree) := Tree.fold highBit addTurn x
def shift (x : Tree) := Tree.fold highBit wireTurn x

theorem shift_cons (a b : Tree) : shift (.fork a b) = .fork (flag a) (shift b) := by
  cases b <;> rfl


theorem ripple_shift (x : Tree) : ripple x = shift x := by
  induction x with
  | nil => rfl
  | fork a b _ ih =>
    rw [shift_cons]
    change addTurn (.fork (.fork a b) (.fork (ripple a) (ripple b))) = _
    rw [ih]
    cases b with
    | nil => cases a <;> rfl
    | fork u v => rw [shift_cons]; cases a <;> cases u <;> rfl

def allowed (ω : Relations) (s r : Tree) := ω 0 (.fork s r)
def result (s : Tree) := Tree.fork .nil (.fork s s)
def save (r t : Tree) := Tree.fork (shift r) t
def history (s : Tree) := Tree.fork s .nil

def immediateDevice (ω : Relations) : Device Tree Tree Tree :=
  ⟨allowed ω, fun _ r => ripple r, result⟩

def historyDevice (ω : Relations) : Device Tree Tree Tree :=
  ⟨fun t => allowed ω t.left, fun t r => save r t, fun t => result t.left⟩

def Interface (ω : Relations) :=
  Local (immediateDevice ω) (historyDevice ω) history (fun s t => s = t.left)

def ServiceCoupling (ω : Relations) (P : Predicate) :=
  ∀ r x t, Local (immediateDevice ω) (historyDevice ω)
    history (fun s y => P (.fork s y)) r x t

end OathKernel
