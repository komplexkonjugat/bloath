import OathKernel.Units
import OathKernel.WordValue
import OathKernel.WordReplay

namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/- Use the literal checked equality to derive the numerical readout. -/

theorem checked_ripple (x : Tree) : ripple x = shift x :=
  ripple_claim (fun _ _ => False) (plain fun _ => x) True.intro

theorem shift_value (x : Tree) :
    width (shift x) = width x + 1 ∧ unsigned (shift x) = 2 * unsigned x := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | fork a b _ ih =>
    have high : bit (flag a) = bit a := by cases a <;> rfl
    rw [shift_cons, width, width, unsigned, unsigned, ih.1, ih.2, high, Nat.pow_succ,
      Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (bit a * 2 ^ width b)]
    exact ⟨rfl, rfl⟩

theorem ripple_value (x : Tree) :
    width (ripple x).right = width x ∧
    unsigned (ripple x).right = 2 * unsigned x % 2^width x ∧
    bit (ripple x).left = 2 * unsigned x / 2^width x := by
  obtain ⟨len, v⟩ := shift_value x
  rw [checked_ripple, ← v]
  cases e : shift x with
  | nil =>
    rw [e] at len
    contradiction
  | fork a b =>
    rw [e, width, Nat.succ.injEq] at len
    rw [← len, Tree.right, Tree.left, unsigned, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (unsigned_bound b), Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (unsigned_bound b), Nat.zero_add]
    exact ⟨rfl, rfl, rfl⟩

theorem signed_double (x : Tree) :
    let M : Int := (2^width x : Nat)
    signed (ripple x).right % M = (2 * signed x) % M := by
  dsimp only [signed]
  obtain ⟨w, v, _⟩ := ripple_value x
  rw [w, Int.sub_mul_emod_self_right, Int.mul_sub, ← Int.mul_assoc,
      Int.sub_mul_emod_self_right, v, Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
  rfl

def appendUnits (x y : Tree) :=
  Tree.fold y (fun p => .fork .nil p.right.right) x

def repeatUnits (x y : Tree) :=
  Tree.fold .nil (fun p => appendUnits y p.right.right) x

def oddLoop (x : Tree) := Tree.fold .nil (fun p =>
  let i := p.left.right
  .fork .nil (appendUnits i (appendUnits i p.right.right))) x

theorem oddLoop_checked (x : Tree) : oddLoop x = repeatUnits x x :=
  oddSum_claim (fun _ _ => False) (plain fun _ => x) True.intro

def oddTotal : Nat → Nat
  | 0 => 0
  | n+1 => 2 * n + oddTotal n + 1

theorem width_append (x y : Tree) : width (appendUnits x y) = width x + width y := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | fork a b _ ih =>
    change width (appendUnits b y) + 1 = (width b + 1) + width y
    rw [ih, Nat.succ_add]

theorem width_repeat (x y : Tree) : width (repeatUnits x y) = width x * width y := by
  induction x with
  | nil => exact (Nat.zero_mul _).symm
  | fork a b _ ih =>
    change width (appendUnits y (repeatUnits b y)) = (width b + 1) * width y
    rw [width_append, ih, Nat.succ_mul, Nat.add_comm]

theorem width_odd (x : Tree) : width (oddLoop x) = oddTotal (width x) := by
  induction x with
  | nil => rfl
  | fork a b _ ih =>
    change width (appendUnits b (appendUnits b (oddLoop b))) + 1 = oddTotal (width b + 1)
    rw [width_append, width_append, ih, oddTotal, Nat.two_mul, ← Nat.add_assoc (width b)]

theorem sum_of_odds (n : Nat) : oddTotal n = n*n := by
  have p := congrArg width (oddLoop_checked (units n))
  rwa [width_odd, width_repeat, width_units] at p

/- The fixed-width test vectors enumerate bits from low to high. -/
def lowPair (x : Tree) := Tree.fork (flag x.left) (.fork (flag x.right.left) .nil)
def zeroAnd (x : Tree) := x.select .nil .nil
def highOr (x : Tree) :=
  (zeroAnd x.right.right.right.left).select ((zeroAnd x.right.right.left).select .nil highBit) highBit

def guardedIndex (x : Tree) :=
  (highOr x).select (.fork .nil (lowPair x)) (.fork highBit .nil)

def lowNumber (p : Tree) := bit p.left + 2 * bit p.right.left

theorem check_elimination (x : Tree) :
    guardedIndex x = .fork .nil (lowPair x) ∧ lowNumber (lowPair x) < 4 := by
  refine ⟨masked_claim (fun _ _ => False) (plain fun _ => x) True.intro, ?_⟩
  change bit (flag x.left) + 2 * bit (flag x.right.left) < 4
  cases x.left <;> cases x.right.left <;> exact of_decide_eq_true rfl

theorem discarded_sign (a t : Tree) (h : flag a = flag t.left) :
    let x := Tree.fork a t
    (ripple x).left = flag a ∧ (ripple x).left = (ripple x).right.left ∧
      (ripple x).right = (shift x).right :=
  overflow_claim (fun _ _ => False) (plain fun i => if i = 2 then a else t) h

theorem double_safe (a t : Tree) (h : flag a = flag t.left) :
    let x := Tree.fork a t
    signed (shift x).right = 2 * signed x := by
  let x := Tree.fork a t
  obtain ⟨carry, sign, eq⟩ := discarded_sign a t h
  have hw : width (ripple x).right = width x := (ripple_value x).1
  have full : unsigned (ripple x).right + bit (ripple x).left * 2^width x = 2 * unsigned x := by
    rw [(ripple_value x).2.1, (ripple_value x).2.2, Nat.mul_comm (_ / _), Nat.mod_add_div]
  have same : bit (ripple x).left = bit x.left := by
    rw [carry]
    cases a <;> rfl
  change signed (shift x).right = 2 * signed x
  rw [← eq, signed, signed, hw, ← sign, Int.mul_sub]
  have nz : 2 * (unsigned x : Int) = (unsigned (ripple x).right : Int) +
      (bit (ripple x).left : Int) * ((2^width x : Nat) : Int) := by
    have v := congrArg Int.ofNat full.symm
    change ((2 * unsigned x : Nat) : Int) = ((_ + _ : Nat) : Int) at v
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at v
    exact v
  rw [nz, same, Int.two_mul ((bit x.left : Int) * _), ← Int.sub_sub, Int.add_sub_cancel]

theorem overflow_witness :
    signed (shift (.fork highBit .nil)).right ≠ 2 * signed (.fork highBit .nil) := by decide

end OathKernel
