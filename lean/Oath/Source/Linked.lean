import Oath.BIR.Generic.Batch

/- Source checking and standalone replay read the consumer's full link.
   Avoid rescanning the rest of the frame at each vector count and at
   both ends of each instruction and arithmetic field. The compiler
   equalities below are for the existing v33 reader, on arbitrary input. -/
namespace Oath.Source.Linked
open Oath.BIR Oath.BIR.Generic.V31 Wire
set_option backward.match.sparseCases false

-- A small count only needs to see that many cells.
private def available : (n : Nat) → (bytes : List Nat) → Decidable (n ≤ bytes.length)
  | 0,_ => .isTrue (Nat.zero_le _)
  | n+1,[] => .isFalse (Nat.not_succ_le_zero n)
  | n+1,_::xs =>
    match available n xs with
    | .isTrue h => .isTrue (Nat.succ_le_succ h)
    | .isFalse h => .isFalse fun le => h (Nat.le_of_succ_le_succ le)

private def bounded : Read Nat := do
  let n ← uint
  let bs ← get
  letI := available n bs
  guard (n ≤ bs.length)
  return n

@[csimp] theorem count_eq : count = bounded := by
  have eq : available = fun (n : Nat) (bs : List Nat) => (inferInstance : Decidable (n ≤ bs.length)) := by
    funext n bs
    exact Subsingleton.elim _ _
  unfold bounded
  rw [eq]
  rfl

private abbrev Exact {α : Type} (x : α) := {y // y = x}
private theorem unique {α : Type} {x : α} (a b : Exact x) : a = b :=
  Subtype.ext (a.property.trans b.property.symm)

private structure Suffix where
  key : Nat
  bytes : List Nat
  size : Exact bytes.length

private def Suffix.read (u : Nat) (xs : List Nat) (s : Suffix) : Option (Exact xs.length) :=
  if u == s.key then
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs s.bytes (fun _ => inferInstance) with
    | .isTrue h => some (h.symm ▸ s.size)
    | .isFalse _ => none
  else none

private abbrev Table := Array (List Suffix)
private def bucket (t : Table) (k : Nat) := (k/128) % t.size
private def stride := 16

-- Index every sixteenth suffix once per frame. A lookup needs at most
-- one stride to reach an indexed suffix or the end. On any other list
-- the same function still returns its exact length.
private def lookup (t : Table) (xs : List Nat) : Nat → Exact xs.length
  | 0 => ⟨xs.length,rfl⟩
  | k+1 => withPtrAddr xs (fun u =>
    match (t.getD (bucket t u.toNat) []).findSome? (Suffix.read u.toNat xs) with
    | some size => size
    | none => match xs with
      | [] => ⟨0,rfl⟩
      | _::ys =>
        let n := lookup t ys k
        ⟨n.val+1,by rw [n.property]; rfl⟩) (fun _ _ => unique ..)

private def index (xs : List Nat) (size : Exact xs.length) (t : Table) : Exact (@List.length Nat) :=
  match h : xs with
  | [] => ⟨fun ys => (lookup t ys stride).val,funext fun ys => (lookup t ys stride).property⟩
  | _::ys =>
    let tail : Exact ys.length := ⟨size.val-1,by rw [size.property,List.length_cons,Nat.succ_sub_one]⟩
    if size.val % stride == 0 then
      withPtrAddr xs (fun u =>
        index ys tail (t.modify (bucket t u.toNat) (⟨u.toNat,xs,h.symm ▸ size⟩ :: ·)))
        (fun _ _ => unique ..)
    else index ys tail t
termination_by structural xs

private def lengths (xs : List Nat) : Exact (@List.length Nat) :=
  index xs ⟨xs.length,rfl⟩ (Array.replicate (xs.length / stride + 1) [])

private def pointwise {α β : Type} {f : α → β} (g : ∀ a, Exact (f a)) : Exact f :=
  ⟨fun a => (g a).val,funext fun a => (g a).property⟩

-- Specialize only the paths down to the length queries. Reuse the
-- actual readers, including their bounds, positions and refusal cases.
private def rows : Exact function := by
  refine pointwise fun tables => pointwise fun frame => pointwise fun stop => pointwise fun xs => ?_
  let len := lengths xs
  unfold Exact
  delta function counted instState deadRegs blockAt instruction operands ownershipAt access placeAt
    vector spanned position
  rw [← len.property]
  exact ⟨_,rfl⟩

def fastRows := rows.val
@[csimp] theorem rows_eq : function = fastRows := rows.property.symm

private def specialized : Exact decodeModule := by
  unfold Exact
  delta decodeModule envelope frameAt frameEffects ghosts vector
  exact ⟨_,rfl⟩

def decode := specialized.val
@[csimp] theorem decoded : decodeModule = decode := specialized.property.symm

-- A batch has two image reads. Compile this entry point with the same
-- indexed module reader, independently of any consumer's call graph.
private def batch : Exact Generic.Batch.validate := by
  unfold Exact
  delta Generic.Batch.validate Generic.V31.decode
  exact ⟨_,rfl⟩

def validateBatch := batch.val
@[csimp] theorem batch_eq : Generic.Batch.validate = validateBatch := batch.property.symm

end Oath.Source.Linked
