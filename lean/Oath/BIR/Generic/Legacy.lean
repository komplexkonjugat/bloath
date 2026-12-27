import Oath.BIR.Generic.Scalar

/- The old binary machine uses a continuation for a successful write.
   Keep that continuation arbitrary. In particular a trap cannot be
   justified by picking a convenient continuation. -/
namespace Oath.BIR.Generic.Legacy

set_option backward.match.sparseCases false

def integer (t : Ty) : Integer := ⟨t.width,decide (t = .i64)⟩

def tag : Trap → Nat
  | .overflow => 0 | .divisionByZero => 1 | .shiftOutOfBounds => 2
  | .bounds => 3 | .requiresClause => 4 | .ensuresClause => 5

def annotation (inferred : Bool) : Bounds := if inferred then .proved else .checked

def action (d : Nat) (t : Ty) (inferred : Bool) (x y : Nat) (op : Bin) : Action :=
  let check := fun a => Action.guard (.arithmetic d (integer t) a x y) (annotation inferred)
  let pureOp := fun k => Action.binary d (integer t) k x y
  match op with
  | .add => check .add | .sub => check .sub | .mul => check .mul
  | .div => check .div | .rem => check .rem | .shl => check .shl | .shr => check .shr
  | .bitAnd => pureOp 9 | .bitOr => pureOp 10
  | .eq => pureOp 21 | .ne => pureOp 22 | .lt => pureOp 23
  | .le => pureOp 24 | .gt => pureOp 25 | .ge => pureOp 26

inductive Agrees (s : State) (m : Memory) (d : Nat) (k : Nat → Move) :
    Move → Packets.Op (.run s) → Prop where
  | value (n : Nat) : Agrees s m d k (k n) (.tick (.run (write s d n)) m)
  | trap (kind : Trap) (o : Origin) :
      Agrees s m d k (.stop (.trap kind o)) (finish s m (.trap (tag kind) o))
  | gap (o : Origin) : Agrees s m d k (.stop (.proofGap o)) (finish s m (.proofGap o))

theorem profile {t : Ty} (h : a < 2^t.bits) :
    a < (integer t).modulus ∧ (integer t).value a = a ∧
      ¬ ((integer t).signed = true ∧ a = (integer t).modulus/2) := by
  by_cases signed : t = .i64
  · subst t
    have low : a < (integer .i64).modulus / 2 := h
    have raw : a < (integer .i64).modulus :=
      Nat.lt_of_lt_of_le h (by decide : 2^Ty.i64.bits ≤ (integer .i64).modulus)
    refine ⟨raw,?_,fun bad => Nat.ne_of_lt low bad.2⟩
    simp only [Integer.value,decide_eq_false (Nat.not_le.mpr low),Bool.and_false,
      Bool.false_eq_true,ite_false]
  · simp only [Ty.bits,ite_eq_right signed] at h
    exact ⟨h,by simp [integer,Integer.value,signed],by simp [integer,signed]⟩

theorem fits (t : Ty) (n : Nat) : (integer t).fits n = true ↔ n < 2^t.bits := by
  rw [Integer.fits_iff]
  by_cases signed : t = .i64
  · subst t
    rw [ite_eq_left (by rfl)]
    have lo := Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg
      ((integer .i64).modulus/2))) (Int.natCast_nonneg n)
    rw [and_iff_right lo,Int.ofNat_lt]
    rfl
  · simp only [integer,Ty.bits,ite_eq_right signed,decide_eq_false signed,
      Bool.false_eq_true,ite_false,Int.natCast_nonneg,true_and,Int.ofNat_lt,Integer.modulus]

theorem checked_nat (t : Ty) (n : Nat) :
    (if (integer t).fits n then Except.ok ((integer t).encode n) else .error 0) =
      if n < 2^t.bits then .ok n else .error 0 := by
  by_cases small : n < 2^t.bits
  · rw [ite_eq_left ((fits t n).mpr small),ite_eq_left small,Integer.encode_nat,
      Nat.mod_eq_of_lt (profile small).1]
  · rw [ite_eq_right (mt (fits t n).mp small),ite_eq_right small]

-- A negative i64 difference leaves the legacy profile. All other
-- failures, including unsigned underflow and false proof annotations,
-- have a common observation. Nonnegative i64 operands use 63 value bits.
theorem binary {t : Ty} {op : Bin} (ha : a < 2^t.bits) (hb : b < 2^t.bits)
    (shared : t = .i64 → op = .sub → b ≤ a)
    (read : word s x = some a) (other : word s y = some b)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) (o : Origin)
    (inferred : Bool) (k : Nat → Move) :
    Agrees s m d k (arithmetic t op inferred o a b k)
      (execute p mode s m {action := action d t inferred x y op,origin := o}) := by
  obtain ⟨ra,va,notMin⟩ := profile ha
  obtain ⟨rb,vb,_⟩ := profile hb
  let run := fun op => checked s m o (.arithmetic d (integer t) op x y) (annotation inferred)
  let fail := fun kind => Move.stop (if inferred then .proofGap o else .trap kind o)
  have pass (u : Arithmetic) (n : Nat) (ok : calculate (integer t) u a b = .ok n) :
      Agrees s m d k (k n) (run u) := by
    obtain ⟨_,_,replace,step⟩ := arithmetic_success read other ra rb ok m d o
    cases inferred <;> simp only [run,annotation,Bool.false_eq_true,ite_false,ite_true,replace,step]
    all_goals exact .value _
  have stop (u : Arithmetic) (kind : Trap) (bad : calculate (integer t) u a b = .error (tag kind)) :
      Agrees s m d k (fail kind) (run u) := by
    obtain ⟨_,trap,gap⟩ := arithmetic_failure read other ra rb bad m d o
    cases inferred <;> simp only [run,fail,annotation,Bool.false_eq_true,ite_false,ite_true,trap,gap]
    · exact .trap _ _
    · exact .gap _
  have bounded (u : Arithmetic) (n : Nat) (eq : calculate (integer t) u a b =
      if n < 2^t.bits then .ok n else .error 0) :
      Agrees s m d k (if n < 2^t.bits then k n else fail .overflow) (run u) := by
    split
    · next h => exact pass u n (eq.trans (ite_eq_left h))
    · next h => exact stop u .overflow (eq.trans (ite_eq_right h))
  have pureOp (tag n : Nat) (eq : plain (integer t) tag a b = some n) :
      Agrees s m d k (k n)
        (execute p mode s m {action := .binary d (integer t) tag x y,origin := o}) := by
    simp [execute,read,other,eq]
    exact .value _
  cases op with
  | add =>
    apply bounded .add (a+b)
    simp only [calculate,va,vb,← Int.natCast_add]
    exact checked_nat t _
  | mul =>
    apply bounded .mul (a*b)
    simp only [calculate,va,vb,← Int.natCast_mul]
    exact checked_nat t _
  | sub =>
    have small : a-b < 2^t.bits := Nat.lt_of_le_of_lt (Nat.sub_le ..) ha
    by_cases nonneg : b ≤ a
    · have diff : calculate (integer t) .sub a b = .ok (a-b) := by
        simp only [calculate,va,vb,← Int.ofNat_sub nonneg]
        exact (checked_nat t _).trans (ite_eq_left small)
      by_cases signed : t = .i64
      · have bound : a-b < 2^63 := by subst t; exact small
        simp only [arithmetic,ite_eq_left signed,ite_eq_left (And.intro nonneg bound)]
        exact pass .sub _ diff
      · simp only [arithmetic,ite_eq_right signed,ite_eq_left nonneg]
        exact pass .sub _ diff
    · have unsigned : t ≠ .i64 := fun h => nonneg (shared h rfl)
      have neg := Int.sub_neg_of_lt (Int.ofNat_lt.mpr (Nat.lt_of_not_ge nonneg))
      simp only [arithmetic,ite_eq_right unsigned,ite_eq_right nonneg]
      apply stop .sub .overflow
      have bad : ¬ (integer t).fits ((a : Int) - b) = true := by
        rw [Integer.fits_iff,ite_eq_right (by simp [integer,unsigned])]
        exact fun h => Int.not_le.mpr neg h.1
      simp only [calculate,va,vb,ite_eq_right bad,tag]
  | div | rem =>
    by_cases zero : b = 0
    · subst b
      first
      | exact stop .div .divisionByZero (divrem_zero _ _).1
      | exact stop .rem .divisionByZero (divrem_zero _ _).2
    · have pair := divrem_exact (t := integer t) (a := a) zero (fun h => notMin ⟨h.1,h.2.1⟩)
      rw [va,vb] at pair
      have div : calculate (integer t) .div a b = .ok ((integer t).encode (a/b : Nat)) := pair.1
      have rem : calculate (integer t) .rem a b = .ok ((integer t).encode (a%b : Nat)) := pair.2
      have small : a/b < (integer t).modulus := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero zero)).mpr
        (Nat.lt_of_lt_of_le ra (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)))
      rw [Integer.encode_nat,Nat.mod_eq_of_lt small] at div
      rw [Integer.encode_nat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) ra)] at rem
      simp only [arithmetic,ite_eq_right zero]
      first | exact pass .div _ div | exact pass .rem _ rem
  | shl | shr =>
    by_cases count : b < t.width
    · simp only [arithmetic,ite_eq_left count]
      have pair := shift_exact (t := integer t) count a
      first
      | exact pass .shl _ (by rw [pair.1,Nat.shiftLeft_eq]; rfl)
      | exact pass .shr _ (by rw [pair.2,logical_right ra va,Nat.shiftRight_eq_div_pow])
    · simp only [arithmetic,ite_eq_right count]
      have pair := shift_excess (t := integer t) (Nat.le_of_not_lt count) a
      first | exact stop .shl .shiftOutOfBounds pair.1 | exact stop .shr .shiftOutOfBounds pair.2
  | bitAnd | bitOr | eq | ne | lt | le | gt | ge =>
    simp only [action,arithmetic]
    apply pureOp
    simp [plain,guard,ra,rb,va,vb,Int.ofNat_inj,Int.ofNat_lt,Int.ofNat_le] <;> rfl

theorem cast {t u : Ty} (ha : a < 2^t.bits) (read : word s x = some a)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    let act := Action.cast d (integer t) (integer u) x
    execute p mode s m {action := act} = .tick (.run (write s d (a % 2^u.width))) m ∧
    (t.width ≤ u.width → execute p mode s m {action := act} = .tick (.run (write s d a)) m) := by
  obtain ⟨raw,val,_⟩ := profile ha
  have step := (unary_steps read raw p mode m d (integer u)).2.2.1
  rw [val,Integer.encode_nat] at step
  refine ⟨step,fun le => ?_⟩
  have small : a < (integer u).modulus :=
    Nat.lt_of_lt_of_le raw (Nat.pow_le_pow_right (by decide) le)
  rwa [Nat.mod_eq_of_lt small] at step

theorem denial (p : Code) (mode : Mode) (s : State) (kind : Trap) (o : Origin) :
    terminalExit p mode s (tag kind) o = .denied ↔
      terminal mode s.saved.length kind o = .denied := by
  rw [entry_denied,Oath.BIR.denied_iff]
  cases kind <;> cases s.saved <;> simp [tag]

end Oath.BIR.Generic.Legacy
