import Oath.Wasm.Complete.Fields

namespace Oath.Wasm.Structural.Complete
set_option backward.match.sparseCases false

-- Only checked bodies are encoded. Keep the two prefixed families
-- disjoint, including their reserved memory bytes.
def wordBytes : Instr → Bytes
  | .saturating k => [0xfc,k]
  | op => (Linear.instruction op).getD []

def encodable : Instr → Bool
  | .unreachable | .nop | .loop .empty | .branchIf .empty | .finish | .ret
  | .select none | .memoryCopy | .memoryFill => true
  | .br i | .call i | .localGet i | .localSet i | .globalGet i | .globalSet i => i < 2^32
  | .int32 z => decide (Signed 32 z)
  | .int64 z => decide (Signed 64 z)
  | .numeric k => decide (0x45 ≤ k ∧ k ≤ 0xc4)
  | .saturating k => k < 8
  | .access k a => decide (0x28 ≤ k ∧ k ≤ 0x3e ∧ a.align ≤ scalarAlign k ∧ a.offset < 2^32)
  | _ => false

variable {k n : Nat} {op : Instr} {a : MemArg} {xs : List Instr} {stack : List Bool}

theorem numeric_field (lo : 0x45 ≤ k) (hi : k ≤ 0xc4) :
    Writes instruction [k] (.numeric k) := by
  have lt := Nat.lt_of_le_of_lt hi (by decide : 0xc4 < 256)
  refine ⟨(Writes.byte lt).bytes,fun tail => ?_⟩
  simp only [List.singleton_append,instruction,bind,StateT.bind,byte,ite_eq_left lt,Option.bind]
  split <;> try contradiction
  have gt := Nat.lt_of_lt_of_le (by decide : 62 < 69) lo
  rw [decide_eq_false (Nat.not_le_of_lt gt),Bool.and_false,ite_eq_right (by decide)]
  simp only [guard,ite_eq_left (And.intro lo hi)]; rfl

theorem access_field (lo : 0x28 ≤ k) (hi : k ≤ 0x3e)
    (align : a.align ≤ scalarAlign k) (offset : a.offset < 2^32) :
    Writes instruction (k::uleb 5 a.align ++ uleb 5 a.offset) (.access k a) := by
  have lt := Nat.lt_of_le_of_lt hi (by decide : 0x3e < 256)
  have cap : scalarAlign k < 2^32 := by unfold scalarAlign; split <;> decide
  have x := write32 (Nat.lt_of_le_of_lt align cap)
  have y := write32 offset
  refine ⟨((Writes.byte lt).bytes.append x.bytes).append y.bytes,fun tail => ?_⟩
  simp only [List.cons_append,List.append_assoc,instruction,bind,StateT.bind,byte,ite_eq_left lt,Option.bind]
  split <;> try contradiction
  rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,decide_eq_true hi⟩)]
  simp only [memArg,bind,StateT.bind,x.get,Option.bind,guard,ite_eq_left align,
    pure,StateT.pure,y.get]

theorem saturating_field (lt : k < 8) : Writes instruction [0xfc,k] (.saturating k) := by
  have eq : ∀ i : Fin 8, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by decide
  rcases eq ⟨k,lt⟩ with h|h|h|h|h|h|h|h <;> simp only at h <;> subst k <;> exact ⟨rfl,fun _ => rfl⟩

theorem indexed_field {f : Nat → Instr} {tag : Nat}
    (key : tag < 256)
    (eq : ∀ bs, instruction (tag::bs) = (u32 bs).map (fun p => (f p.1,p.2)))
    (small : n < 2^32) : Writes instruction (tag::uleb 5 n) (f n) := by
  refine ⟨(Writes.byte key).bytes.append (write32 small).bytes,fun tail => ?_⟩
  rw [List.cons_append,eq,(write32 small).get]; rfl

theorem op_field (ok : encodable op) : Writes instruction (wordBytes op) op := by
  cases op <;> try contradiction
  all_goals try exact ⟨rfl,fun _ => rfl⟩
  case loop ty => cases ty <;> first | contradiction | exact ⟨rfl,fun _ => rfl⟩
  case branchIf ty => cases ty <;> first | contradiction | exact ⟨rfl,fun _ => rfl⟩
  case select ty => cases ty <;> first | contradiction | exact ⟨rfl,fun _ => rfl⟩
  case numeric => exact numeric_field (of_decide_eq_true ok).1 (of_decide_eq_true ok).2
  case access =>
    obtain ⟨lo,hi,x,y⟩ := of_decide_eq_true ok
    exact access_field lo hi x y
  case saturating => exact saturating_field (of_decide_eq_true ok)
  case int32 z =>
    have h := writeI32 (of_decide_eq_true ok)
    refine ⟨(Writes.byte (by decide : 65 < 256)).bytes.append h.bytes,fun t => ?_⟩
    change (Wasm.i32 (sleb 5 z ++ t)).bind (fun p => some (Instr.int32 p.1,p.2)) = _
    rw [h.get]; rfl
  case int64 z =>
    have h := writeI64 (of_decide_eq_true ok)
    refine ⟨(Writes.byte (by decide : 66 < 256)).bytes.append h.bytes,fun t => ?_⟩
    change (Wasm.i64 (sleb 10 z ++ t)).bind (fun p => some (Instr.int64 p.1,p.2)) = _
    rw [h.get]; rfl
  all_goals
    first
      | apply indexed_field (tag := 12) (f := .br)
      | apply indexed_field (tag := 16) (f := .call)
      | apply indexed_field (tag := 32) (f := .localGet)
      | apply indexed_field (tag := 33) (f := .localSet)
      | apply indexed_field (tag := 35) (f := .globalGet)
      | apply indexed_field (tag := 36) (f := .globalSet)
    · decide
    · intro bs; change (u32 bs).bind _ = _; cases u32 bs <;> rfl
    · exact of_decide_eq_true ok

def delimit (s : List Bool) : Instr → Option (List Bool)
  | .loop _ => some (false::s)
  | .branchIf _ => some (true::s)
  | .finish => s.tail?
  | op => if labelsOK s.length op then some s else none

def balanced : List Bool → List Instr → Bool
  | _,[] => false
  | s,op::ops =>
    encodable op && if ops.isEmpty then s.isEmpty && op == .finish
      else (delimit s op).any fun t => balanced t ops

theorem consume {r : Read α} {x : α} {input tail : Bytes} (got : r input = some (x,tail))
    (f : α → Read β) : (r >>= f) input = f x tail := by
  change (r input).bind (fun p => f p.1 p.2) = _
  rw [got]; rfl

private def follow (fuel : Nat) (s : List Bool) (acc : List Instr) (op : Instr) : Read (List Instr) := do
  let ops := op::acc
  match op with
  | .block _ | .loop _ => Wasm.scan fuel (false::s) ops
  | .branchIf _ => Wasm.scan fuel (true::s) ops
  | .otherwise =>
    let true::tail := s | failure
    Wasm.scan fuel (false::tail) ops
  | .finish =>
    match s with
    | [] => return ops.reverse
    | _::tail => Wasm.scan fuel tail ops
  | _ =>
    guard (labelsOK s.length op)
    Wasm.scan fuel s ops

theorem scan_next {s t : List Bool} (ok : encodable op) (step : delimit s op = some t)
    (acc : List Instr) (tail : Bytes) (fuel : Nat) :
    Wasm.scan (fuel+1) s acc (wordBytes op ++ tail) = Wasm.scan fuel t (op::acc) tail := by
  change (instruction >>= follow fuel s acc) _ = _
  rw [consume ((op_field ok).get _)]
  cases op <;> try contradiction
  case finish => cases s <;> cases step; rfl
  case loop | branchIf => cases step; rfl
  case br i =>
    change (if decide (i ≤ s.length) then some s else none) = some t at step
    split at step <;> cases step
    rename_i lt
    change (do guard (decide (i ≤ s.length)); Wasm.scan fuel s (.br i::acc)) tail = _
    rw [lt]; rfl
  all_goals cases step; rfl

theorem scan_field (ok : balanced stack xs) :
    Octets (xs.flatMap wordBytes) ∧ xs.length ≤ (xs.flatMap wordBytes).length ∧
    ∀ fuel, xs.length ≤ fuel → ∀ acc,
      Wasm.scan fuel stack acc (xs.flatMap wordBytes) = some (acc.reverse ++ xs,[]) := by
  induction xs generalizing stack with
  | nil => contradiction
  | cons op xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    have field := op_field one
    rw [List.flatMap_cons]
    cases xs with
    | nil =>
      have h : (stack.isEmpty && op == .finish) = true := rest
      simp only [Bool.and_eq_true_iff,List.isEmpty_iff,beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨field.bytes.append rfl,Nat.le_refl _,?_⟩
      rintro (_|fuel) len acc
      · contradiction
      · change (instruction >>= follow fuel [] acc) _ = _
        rw [consume (field.get _)]
        change some ((Instr.finish::acc).reverse,[]) = _
        rw [List.reverse_cons]
    | cons x xs =>
      obtain ⟨s,step,h⟩ := any_some (show (delimit stack op).any (fun t => balanced t (x::xs)) from rest)
      obtain ⟨bytes,len,read⟩ := ih h
      have pos : 1 ≤ (wordBytes op).length := by
        have get := field.done
        cases eq : wordBytes op with
        | nil => rw [eq] at get; contradiction
        | cons => exact Nat.succ_pos _
      refine ⟨field.bytes.append bytes,?_,?_⟩
      · rw [List.length_append,List.length_cons,Nat.add_comm]
        exact Nat.add_le_add pos len
      · rintro (_|fuel) bound acc
        · contradiction
        · rw [scan_next one step,read fuel (Nat.le_of_succ_le_succ bound),List.reverse_cons,
            List.append_assoc,List.singleton_append]

theorem expression_field (ok : balanced [] xs) :
    Octets (xs.flatMap wordBytes) ∧ expression (xs.flatMap wordBytes) = some (xs,[]) :=
  let h := scan_field ok
  ⟨h.1,h.2.2 _ h.2.1 []⟩

end Oath.Wasm.Structural.Complete
