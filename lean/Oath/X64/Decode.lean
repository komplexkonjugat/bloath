import Oath.X64.Vector

namespace Oath.X64
set_option backward.match.sparseCases false

/-- Supported instruction syntax. Construction requires representable
    fields, a legal combination of operands and the architectural length
    limit. None of these conditions runs the byte reader. -/
structure Inst where
  fields : Fields
  operation : Operation
  representable : Fields.codec.valid fields
  legal : fields.interpret = some operation
  size : 1 ≤ (Fields.codec.write fields).length ∧ (Fields.codec.write fields).length ≤ 15

def encode (i : Inst) := Fields.codec.write i.fields
def Inst.length (i : Inst) := (encode i).length

theorem Inst.prefixes (i : Inst) :
    i.fields.head.clean = true ∧ (i.operation.name.control = true → i.fields.head.pp = 0) := by
  obtain ⟨clean,ctl⟩ := Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp i.legal).2
  refine ⟨clean,fun h => ?_⟩
  rw [h,Bool.not_true,Bool.false_or] at ctl
  exact Nat.eq_of_beq_eq_true ctl

def readInst (xs : Octets) : Option (Inst × Octets) := do
  let ⟨(f,rest),h⟩ ← (Fields.codec.read xs).attach
  let ⟨op,e⟩ ← f.interpret.attach
  let n := (Fields.codec.write f).length
  if hn : 1 ≤ n ∧ n ≤ 15 then
    return (⟨f,op,(Fields.codec.exactBytes h).1,e,hn⟩,rest)
  else none

def decode (xs : Octets) : Option Inst := (readInst xs).map Prod.fst

theorem readInst_exact {i : Inst} (h : readInst xs = some (i,rest)) :
    xs = encode i ++ rest := by
  obtain ⟨⟨⟨f,ys⟩,hf⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨op,ho⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
    exact (Fields.codec.exactBytes hf).2
  · contradiction

theorem readInst_encode (i : Inst) (rest : Octets) :
    readInst (encode i ++ rest) = some (i,rest) := by
  have hr := Fields.codec.roundTrip i.fields i.representable rest
  refine Option.bind_eq_some_iff.mpr ⟨⟨(i.fields,rest),hr⟩,Option.attach_eq_some_iff.mpr hr,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨⟨i.operation,i.legal⟩,Option.attach_eq_some_iff.mpr i.legal,?_⟩
  dsimp only
  rw [dite_eq_left i.size]
  rfl

theorem decode_encode (i : Inst) : decode (encode i) = some i := by
  have h := readInst_encode i []
  rw [List.append_nil] at h
  rw [decode,h]
  rfl

theorem decode_exact {i : Inst} (h : decode xs = some i) :
    xs.take i.length = encode i ∧ i.length ≤ xs.length ∧
    readInst xs = some (i,xs.drop i.length) := by
  obtain ⟨⟨j,rest⟩,read,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain rfl := readInst_exact read
  change (encode j ++ rest).take (encode j).length = _ ∧
    (encode j).length ≤ _ ∧ _ = some (j,(encode j ++ rest).drop (encode j).length)
  rw [List.take_left,List.drop_left,List.length_append]
  exact ⟨rfl,Nat.le_add_right ..,read⟩

/-- Even replacing the entire unconsumed suffix leaves every field,
    operand and the length unchanged. -/
theorem decode_suffix {i : Inst} (h : decode xs = some i) (ys : Octets) :
    readInst (xs.take i.length ++ ys) = some (i,ys) := by
  rw [(decode_exact h).1,readInst_encode]

theorem decode_append (h : decode xs = some i) (ys : Octets) :
    decode (xs ++ ys) = some i := by
  obtain ⟨⟨j,rest⟩,read,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [readInst_exact read,List.append_assoc,decode,readInst_encode]
  rfl

def decodeAt (a : Bytes) (start stop : Nat) : Option Inst :=
  if start ≤ stop ∧ stop ≤ a.size then decode ((a.toList.drop start).take (stop-start))
  else none

theorem decodeAt_bound {a : Bytes} {i : Inst} (h : decodeAt a start stop = some i) :
    1 ≤ i.length ∧ i.length ≤ 15 ∧ start+i.length ≤ stop ∧ stop ≤ a.size ∧
    (a.toList.drop start).take i.length = encode i := by
  unfold decodeAt at h
  split at h
  · next valid =>
    obtain ⟨eq,le,_⟩ := decode_exact h
    have size := Nat.le_trans le (List.length_take_le ..)
    rw [List.take_take,Nat.min_eq_left size] at eq
    exact ⟨i.size.1,i.size.2,Nat.add_le_of_le_sub' valid.1 size,valid.2,eq⟩
  · contradiction

theorem decodeAt_window {a b : Bytes} {i : Inst} (h : decodeAt a start stop = some i)
    (room : pos+i.length ≤ limit) (bound : limit ≤ b.size)
    (same : (b.toList.drop pos).take i.length = (a.toList.drop start).take i.length) :
    decodeAt b pos limit = some i := by
  have ok := Nat.le_trans (Nat.le_add_right ..) room
  let xs := (b.toList.drop pos).take (limit-pos)
  have eq : xs.take i.length = encode i := by
    rw [List.take_take,Nat.min_eq_left (Nat.le_sub_of_add_le' room),same,(decodeAt_bound h).2.2.2.2]
  have hit := decode_append (decode_encode i) (xs.drop i.length)
  rw [← eq,List.take_append_drop] at hit
  rw [decodeAt,ite_eq_left ⟨ok,bound⟩]
  exact hit

end Oath.X64
