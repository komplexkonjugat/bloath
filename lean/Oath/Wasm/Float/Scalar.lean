import Oath.Wasm.Float.Layout

namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Datum)
open Linear (Seq)
set_option backward.match.sparseCases false

def operation (d : Map) : FP.Op → Option Seq
  | .move f src _ => do return (← d.scalar f.width src).read
  | .bitcast f r => do return (← d.arg f.width r).read
  | .neg f r => do return monadic f (negOp f) (← d.arg f.width r)
  | .binary f k x y => do
    guard (FP.binaryTag k)
    return binary f k (← d.arg f.width x) (← d.arg f.width y)
  | .math f k r => do
    guard (k < 5)
    return monadic f (mathOp f k) (← d.arg f.width r)
  | .convert f g r => do
    guard (f ≠ g)
    return convert f g (← d.arg f.width r)
  | .fromInt f t r => do
    guard (width t.bits)
    return fromInt f t (← d.arg t.bits r)
  | .toInt f t r => do return toInt f t (← d.arg f.width r)

def fp (d : Map) (op : FP.Op) : Option Chunk := do
  guard (width op.width)
  return scalar d.top op.width (← operation d op) op.arithmetic

variable {d : Map} {c : Site} {ls : Locals} {s : BIR.Generic.State} {op : FP.Op}
  {code : Seq} {q : Chunk}

theorem operation_ok (h : Live d c ls s.frame.get) (w : width op.width)
    (low : operation d op = some code) :
    ∃ a, op.eval s = some a ∧ Outputs c ls code op.arithmetic (op.Choice a) := by
  cases op with
  | move f src take =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨a,hit,rep⟩ := h.scalar get
    exact ⟨a,(FP.move_iff ..).mpr ⟨hit,rep.2⟩,exact_word (load rep.1)⟩
  | bitcast =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨a,hit,rep⟩ := h.arg get
    exact ⟨a,hit,exact_word (load rep.1)⟩
  | neg =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨a,hit,rep⟩ := h.arg get
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨a,hit,rfl⟩,exact_word (neg rep.1 rep.2)⟩
  | binary f k x y =>
    obtain ⟨tag,more⟩ := guarded low
    obtain ⟨_,l,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨a,ha,va⟩ := h.arg l
    obtain ⟨b,hb,vb⟩ := h.arg r
    have tags := of_decide_eq_true tag
    refine ⟨_,(FP.binary_iff ..).mpr ⟨tags,a,b,ha,hb,rfl⟩,?_⟩
    rcases tags with ar|cmp
    · have choice : (FP.Op.binary f k x y).arithmetic = some f := ite_eq_left ar
      unfold FP.Op.Choice
      rw [choice]
      exact arithmetic va.1 vb.1 va.2 vb.2 ar
    · have choice : (FP.Op.binary f k x y).arithmetic = none := ite_eq_right (fun h =>
        Nat.not_le_of_lt (by decide : 19 < 21) (Nat.le_trans cmp.1 h.2))
      unfold FP.Op.Choice
      rw [choice]
      exact exact_word (compare va.1 vb.1 va.2 vb.2 cmp)
  | math f k x =>
    obtain ⟨tag,more⟩ := guarded low
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨a,hit,rep⟩ := h.arg get
    refine ⟨_,(FP.math_iff ..).mpr ⟨tag,a,hit,rfl⟩,?_⟩
    by_cases one : k = 1
    · subst k; exact exact_word (abs rep.1 rep.2)
    · have choice : (FP.Op.math f k x).arithmetic = some f := ite_eq_left one
      unfold FP.Op.Choice
      rw [choice]
      exact math rep.1 rep.2 tag one
  | convert f g x =>
    obtain ⟨ne,more⟩ := guarded low
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨a,hit,rep⟩ := h.arg get
    refine ⟨f.convert g a,?_,conversion rep.1 rep.2 ne⟩
    simp [FP.Op.eval,guard,ne,hit]
  | fromInt f t x =>
    obtain ⟨ok,more⟩ := guarded low
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨a,hit,rep⟩ := h.arg get
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨a,hit,rfl⟩,
      exact_word (from_int f rep.1 rep.2 (size_iff.mp ok))⟩
  | toInt f t x =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨a,hit,rep⟩ := h.arg get
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨a,hit,rfl⟩,exact_word (to_int rep.1 rep.2 (size_iff.mp w))⟩

theorem fp_ok (h : Live d c ls s.frame.get) (low : fp d op = some q) (ty : slots c d.top q.count) :
    ∃ a, op.eval s = some a ∧
      Computes c ls d.top q (fun v => ∃ b, op.Choice a b ∧ v = .word b) := by
  obtain ⟨w,rest⟩ := guarded low
  obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨a,hit,run⟩ := operation_ok h w get
  exact ⟨a,hit,scalar_ok ty run (of_decide_eq_true (Bool.and_eq_true_iff.mp w).2)
    (fun _ => FP.Op.choice_width hit) (fun _ => Iff.rfl)⟩

end Oath.Wasm.Structural.Float
