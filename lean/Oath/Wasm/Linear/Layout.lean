import Oath.Wasm.Sound
import Oath.BIR.Generic.ReleaseDomain

/- Local objects occupy consecutive byte ranges in a descending stack.
   The lowest 16 bytes belong to the panic record. The caller supplies
   the mapped extent between that record and the bottom of the stack. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc)
open Oath.BIR.Opt.Release (Platform lowWord)
set_option backward.match.sparseCases false

inductive Lane where
  | byte | half | full | wide
  deriving DecidableEq

def Lane.bytes : Lane → Nat
  | .byte => 1 | .half => 2 | .full => 4 | .wide => 8
def Lane.bits (k : Lane) := 8*k.bytes
def Lane.load : Lane → Nat
  | .byte => 0x31 | .half => 0x33 | .full => 0x35 | .wide => 0x29
def Lane.store : Lane → Nat
  | .byte => 0x3c | .half => 0x3d | .full => 0x3e | .wide => 0x37

theorem Lane.positive (k : Lane) : 0 < k.bytes := by cases k <;> decide
theorem Lane.word {k : Lane} {v : Nat} (h : v < 2^k.bits) : v < 2^64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by cases k <;> decide))

inductive Kind where
  | scalar
  | owned (lane : Lane) (n : Nat)
  | view (size : Option Nat)
  | fields (capacity : Nat)
  deriving DecidableEq

def Kind.bytes : Kind → Nat
  | .owned k n => k.bytes * n
  | .fields cap => 8 * (cap+1)
  | _ => 0

structure Plan where
  cells : List Kind
  -- Extra parameters contain untruncated view lengths, in parameter order.
  views : List Nat
  budget : Nat
  deriving DecidableEq

def Plan.kind (d : Plan) (l : Layout) (x : Loc) :=
  (lookup d.cells (l.addr x)).getD .scalar

def Plan.offset (d : Plan) (l : Layout) (x : Loc) :=
  ((d.cells.take (l.addr x)).map Kind.bytes).sum

def Plan.size (d : Plan) := (d.cells.map Kind.bytes).sum

def Plan.physical (d : Plan) (l : Layout) : Layout :=
  {l with slots := l.slots+d.views.length, arity := l.arity+d.views.length}

def Plan.addr (d : Plan) (l : Layout) (x : Loc) :=
  if l.addr x < l.arity then l.addr x else l.addr x + d.views.length

def Plan.lengthSlot (d : Plan) (l : Layout) (i : Nat) := l.arity + d.views.idxOf i

structure Space where
  pages : Nat
  floor : Nat
  deriving DecidableEq

def Space.top (r : Space) := pageSize * r.pages
def Space.valid (r : Space) := decide (16 ≤ r.floor ∧ r.floor ≤ r.top ∧ r.pages ≤ 65536)

-- Extent is independent of the mapping. An empty view needs no storage.
def mapped (r : Space) (base n : Nat) :=
  Platform.web.extent base n && decide (n = 0 ∨ (16 ≤ base ∧ base+4*n ≤ r.floor))

def reserve (r : Space) (sp n : Nat) :=
  if r.floor+n ≤ sp ∧ sp ≤ r.top then some (sp-n) else none

variable {d : Plan} {l : Layout} {x y : Loc} {r : Space} {base n i sp a b : Nat}

theorem extent (h : mapped r base n) :
    (n = 0 ∨ base ≠ 0) ∧ n ≤ 536870911 ∧ base+4*n < 2^32 ∧ lowWord n = n :=
  BIR.Opt.Release.web_extent (Bool.and_eq_true_iff.mp h).1

theorem mapped_index (h : mapped r base n) (lt : i < n) :
    16 ≤ base+4*i ∧ base+4*i+4 ≤ r.floor ∧ base+4*i+4 < 2^32 := by
  have end32 := (extent h).2.2.1
  have range := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have nz : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  obtain ⟨lo,hi⟩ := range.resolve_left nz
  have h : base+4*i+4 ≤ base+4*n := by
    rw [Nat.add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _
  exact ⟨Nat.le_trans lo (Nat.le_add_right ..),Nat.le_trans h hi,Nat.lt_of_le_of_lt h end32⟩

theorem allocation (h : reserve r sp n = some a) :
    r.floor ≤ a ∧ a+n = sp ∧ sp ≤ r.top := by
  unfold reserve at h
  split at h
  · next bound =>
    cases h
    exact ⟨Nat.le_sub_of_add_le bound.1,
      Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left ..) bound.1),bound.2⟩
  · contradiction

theorem frame_separation (caller : reserve r sp a = some base)
    (callee : reserve r base b = some i) (live : mapped r x₀ n) (atIndex : j < n) :
    16 ≤ x₀+4*j ∧ x₀+4*j+4 ≤ i ∧ i+b = base ∧ base+a = sp ∧ sp ≤ r.top := by
  have c := allocation caller
  have k := allocation callee
  have v := mapped_index live atIndex
  exact ⟨v.1,Nat.le_trans v.2.1 k.1,k.2.1,c.2⟩

private theorem mono_sum {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [List.sum_cons]; exact Nat.le_trans ih (Nat.le_add_left ..)
  | cons_cons _ _ ih => rw [List.sum_cons,List.sum_cons]; exact Nat.add_le_add_left ih _

private theorem mono_take {i j : Nat} {xs : List Kind} (h : i ≤ j) :
    (xs.take i).Sublist (xs.take j) := by
  induction xs generalizing i j with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ j => exact .cons_cons a (ih (Nat.le_of_succ_le_succ h))

private theorem step_take (xs : List Kind) (i : Nat) :
    xs.take (i+1) = xs.take i ++ (lookup xs i).toList := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (List.cons a) (ih i)

theorem offset_end (d : Plan) (l : Layout) (x : Loc) :
    d.offset l x + (d.kind l x).bytes =
      ((d.cells.take (l.addr x+1)).map Kind.bytes).sum := by
  rw [step_take,List.map_append,List.sum_append]
  unfold Plan.offset Plan.kind
  cases lookup d.cells (l.addr x) <;> simp [Kind.bytes]

theorem fits (d : Plan) (l : Layout) (x : Loc) :
    d.offset l x + (d.kind l x).bytes ≤ d.size := by
  rw [offset_end]
  exact mono_sum ((List.take_sublist ..).map _)

theorem separate (d : Plan) (hx : l.has x) (hy : l.has y) (ne : x ≠ y) :
    d.offset l x + (d.kind l x).bytes ≤ d.offset l y ∨
      d.offset l y + (d.kind l y).bytes ≤ d.offset l x := by
  rw [offset_end,offset_end]
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Layout.separate hx hy h)) with lt|lt
  · exact .inl (mono_sum ((mono_take lt).map _))
  · exact .inr (mono_sum ((mono_take lt).map _))

theorem addr_ne (d : Plan) (hx : l.has x) (hy : l.has y) (ne : x ≠ y) :
    d.addr l x ≠ d.addr l y := by
  have h : l.addr x ≠ l.addr y := fun eq => ne (Layout.separate hx hy eq)
  unfold Plan.addr
  split <;> split
  · exact h
  · next left right => exact Nat.ne_of_lt (Nat.lt_of_lt_of_le left
      (Nat.le_trans (Nat.le_of_not_lt right) (Nat.le_add_right ..)))
  · next left right => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le right
      (Nat.le_trans (Nat.le_of_not_lt left) (Nat.le_add_right ..)))
  · exact fun eq => h (Nat.add_right_cancel eq)

theorem addr_lt (d : Plan) (hx : l.has x) : d.addr l x < (d.physical l).pc := by
  have h := Layout.before_pc hx
  unfold Layout.pc at *
  unfold Plan.addr Plan.physical
  dsimp only
  rw [Nat.add_right_comm l.slots]
  split
  · exact Nat.lt_of_lt_of_le h (Nat.le_add_right ..)
  · exact Nat.add_lt_add_right h _

theorem addr_gap (d : Plan) (l : Layout) (x : Loc) (lt : i < d.views.length) :
    d.addr l x ≠ l.arity+i := by
  unfold Plan.addr
  split
  · next h => exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right ..))
  · next h => exact Nat.ne_of_gt (Nat.add_lt_add_of_le_of_lt (Nat.le_of_not_lt h) lt)

end Oath.Wasm.Structural.Linear
