/- Checked local tables for immutable operand graphs. An address can
   select a bucket but cannot establish equality or justify a result. -/
namespace Oath.Sharing
set_option backward.match.sparseCases false
variable {α β : Type}

-- One bucket per potential operand, rounded to a prime. Store the full
-- keys so two addresses in the same bucket never trigger a tree walk.
abbrev Table (α : Type) := Array (List α)
def buckets := 4099
def emptyTable : Table α := Array.replicate buckets []
def bucket (t : Table α) (key : Nat) := t.getD (key % buckets) []
def put (t : Table α) (key : Nat) (item : α) := t.modify (key % buckets) (item :: ·)

def address [Subsingleton β] (v : α) (k : Nat → β) : β :=
  withPtrAddr v (fun i => k i.toNat) fun _ _ => Subsingleton.elim _ _

structure Pair (α : Type) where
  i : Nat
  j : Nat
  left : α
  right : α
  equal : left = right

abbrev Pairs (α : Type) := Table (Pair α)
def emptyPairs : Pairs α := emptyTable

private def Pair.matchesAt (p : Pair α) (confirm : DecidableEq α) (i j : Nat)
    (v w : α) : Option (PLift (v = w)) :=
  if p.i == i && p.j == j then
    match confirm v p.left, confirm w p.right with
    | .isTrue l,.isTrue r => some ⟨l.trans (p.equal.trans r.symm)⟩
    | _,_ => none
  else none

-- A comparison can revisit a pair even if the graphs have no common
-- allocation. Keep both objects alive and check identity on matching
-- full addresses. On a miss the caller descends with the same table.
-- A negative decision ends the comparison, so only store successes.
def reuse [Subsingleton β] (confirm : DecidableEq α) (v w : α) (c : Pairs α)
    (done : Decidable (v = w) → Pairs α → β)
    (miss : (Decidable (v = w) → Pairs α → β) → β) : β :=
  address v fun i => address w fun j =>
    if i == j then done (confirm v w) c else
    let key := i + 257*j
    match (bucket c key).findSome? (·.matchesAt confirm i j v w) with
    | some eq => done (.isTrue eq.down) c
    | none => miss fun d t =>
      match d with
      | .isTrue h => done d (put t key ⟨i,j,v,w,h⟩)
      | .isFalse _ => done d t

end Oath.Sharing
