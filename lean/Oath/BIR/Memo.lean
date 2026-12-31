import Oath.Sharing

/- Local memoization for the two LLVM expression traversals. The address
   only selects candidates. Each hit transports a checked equation along
   an equality of the original operands. -/
namespace Oath.Sharing.Memo
variable {α β γ : Type} {f : α → β}

abbrev Exact (a : β) := {y // y = a}

instance (a : β) : Subsingleton (Exact a) :=
  ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩

structure Entry (f : α → β) where
  key : Nat
  node : α
  result : Exact (f node)

abbrev Cache (f : α → β) := Table (Entry f)

private def read (confirm : DecidableEq α) (key : Nat) (v : α) (e : Entry f) : Option (Exact (f v)) :=
  if key == e.key then
    match confirm v e.node with
    | .isTrue eq => some (eq.symm ▸ e.result)
    | .isFalse _ => none
  else none

abbrev Finish (f : α → β) (v : α) (γ : Type) := Exact (f v) → Cache f → γ

def visit [Subsingleton γ] (confirm : DecidableEq α) (v : α) (c : Cache f)
    (done : Finish f v γ) (miss : Finish f v γ → γ) : γ :=
  address v fun key =>
    match (bucket c key).findSome? (read confirm key v) with
    | some t => done t c
    | none => miss fun t next => done t (put next key ⟨key,v,t⟩)

end Oath.Sharing.Memo
