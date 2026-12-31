import Oath.Wasm.LLVM.Loops.Progress
import Oath.Wasm.Linear.Bytes

/- A segment uses one valuation for both machines. Lengths, array
   versions and memory versions are distinct. A load equation mentions
   the particular version read, even across a store to the same byte. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Generic (Integer Arithmetic calculate Datum sliceWord)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Model where
  env : Env
  slice : List Nat
  array : Nat → Nat → Nat
  mem : Nat → Memory

inductive Cell where
  | scalar (x : E)
  | slice
  | array (n version : Nat)
  deriving DecidableEq

def Cell.value (r : Model) : Cell → Datum
  | .scalar x => .word (x.eval r.env)
  | .slice => .slice 32 r.slice
  | .array n v => .owned 8 n (r.array v)

inductive Law where
  | test (x : E) (b : Bool)
  | same (x y : E)
  | arith (t : Integer) (op : Arithmetic) (x y z : E)
  | narrow (x : E) (w : Nat) (z : E)
  | size (x : E)
  | init (n : Nat) (x : E) (v : Nat)
  | read (c : Cell) (i x : E)
  | write (n v : Nat) (i x : E) (v' : Nat)
  | numeric (k : Nat) (x y z : E)
  | load (v n : Nat) (addr x : E)
  | store (v n : Nat) (addr x : E) (v' : Nat)
  | fill (v : Nat) (addr x n : E) (v' : Nat)
  deriving DecidableEq

def Law.holds (r : Model) : Law → Prop
  | .test x b => taken (x.eval r.env) = b
  | .same x y => x.eval r.env = y.eval r.env
  | .arith t op x y z => calculate t op (x.eval r.env) (y.eval r.env) = .ok (z.eval r.env)
  | .narrow x w z => x.eval r.env % 2^w = z.eval r.env
  | .size x => r.slice.length = x.eval r.env ∧ r.slice.length < 2^64
  | .init _ x v => r.array v = fun _ => x.eval r.env
  | .read c i x =>
    match c with
    | .scalar _ => False
    | .slice => i.eval r.env < r.slice.length ∧ r.slice.length < 2^64 ∧
      sliceWord r.slice (i.eval r.env) = x.eval r.env
    | .array n v => i.eval r.env < n ∧ n < 2^64 ∧ r.array v (i.eval r.env) = x.eval r.env
  | .write n v i x v' => i.eval r.env < n ∧ n < 2^64 ∧
      BIR.storeByte (r.array v) (i.eval r.env) (x.eval r.env) = r.array v'
  | .numeric k x y z => ∃ a, Numeric.two k (x.eval r.env) (y.eval r.env) = .exact a ∧
      word .i32 a = word .i32 (z.eval r.env)
  | .load v n a x => (r.mem v).load (a.eval r.env) n = some (x.eval r.env)
  | .store v n a x v' => (r.mem v).store (a.eval r.env) n (x.eval r.env) = some (r.mem v')
  | .fill v a x n v' => (r.mem v).fill (a.eval r.env) (x.eval r.env) (n.eval r.env) = some (r.mem v')

abbrev Laws := List Law
def Valid (g : Laws) (r : Model) := ∀ l ∈ g, l.holds r

theorem cons {l g r} : Valid (l::g) r ↔ l.holds r ∧ Valid g r := by
  simp only [Valid,List.forall_mem_cons]

theorem append {g h r} : Valid (g++h) r ↔ Valid g r ∧ Valid h r := by
  simp only [Valid,List.forall_mem_append]

def query {α : Type} (g : Laws) (f : Law → Option α) (key : α → Law) :
    Build fun x => ∀ r, Valid g r → (key x).holds r := do
  let x ← g.findSome? f
  if h : key x ∈ g then return ⟨x,fun _ ok => ok _ h⟩ else none

def test (g : Laws) (x : E) : Build fun b => ∀ r, Valid g r → taken (x.eval r.env) = b :=
  match x with
  | .num a => some ⟨taken a,fun _ _ => rfl⟩
  | a => query g (fun | .test y b => if y = a then some b else none | _ => none) (.test a)

def arith (g : Laws) (t : Integer) (op : Arithmetic) (x y : E) :=
  query g (fun
    | .arith u k a b z => if (t,op,x,y) = (u,k,a,b) then some z else none
    | _ => none) (.arith t op x y)

def narrow (g : Laws) (x : E) (w : Nat) :
    Build fun z : E => ∀ r, Valid g r → x.eval r.env % 2^w = z.eval r.env :=
  if h : x.hi < 2^w then some ⟨x,fun r _ => Nat.mod_eq_of_lt (E.small r.env h)⟩
  else query g (fun | .narrow a u z => if (x,w) = (a,u) then some z else none | _ => none) (.narrow x w)

def eqz (x : E) := E.make .eq x (.num 0)
theorem eqz_bool (ρ : Env) {x b} (h : E.eval ρ x = Bool.toNat b) :
    (eqz x).eval ρ = (!b).toNat := by
  rw [eqz,E.make_eval,h]; cases b <;> rfl

def equalityLatch (d : Nat) : Bool := decide (d = 1)

theorem unit_latch {d i n : Nat} (ok : equalityLatch d) (live : i < n) :
    (i+d ≠ n ↔ i+d < n) := by
  have one : d = 1 := of_decide_eq_true ok
  subst d
  exact ⟨fun h => Nat.lt_of_le_of_ne live h,Nat.ne_of_lt⟩

theorem reject_skip {d : Nat} (h : 2 ≤ d) :
    equalityLatch d = false ∧ 0 < 1 ∧ 0+d ≠ 1 ∧ ¬0+d < 1 := by
  have lt : 1 < d := h
  simp [equalityLatch,Nat.ne_of_gt lt,Nat.not_lt_of_ge (Nat.le_of_lt lt)]

def half (w a b : Nat) := BIR.Generic.bits (· && ·) w a b + BIR.Generic.bits (· != ·) w a b / 2

theorem split_sum {w a b : Nat} (ha : a < 2^w) (hb : b < 2^w) :
    2 * BIR.Generic.bits (· && ·) w a b + BIR.Generic.bits (· != ·) w a b = a+b := by
  induction w generalizing a b with
  | zero =>
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha),
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)]; rfl
  | succ w ih =>
    rw [Nat.pow_succ] at ha hb
    have eq := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr ha)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hb)
    rw [BIR.Generic.bits,BIR.Generic.bits]
    have low (x y : Bool) : 2*(x && y).toNat + (x != y).toNat = x.toNat+y.toNat := by
      cases x <;> cases y <;> rfl
    have unit (c : Nat) : (decide (c%2 = 1)).toNat = c%2 := by
      rcases Nat.mod_two_eq_zero_or_one c with h|h <;> rw [h] <;> rfl
    have sum := low (decide (a%2 = 1)) (decide (b%2 = 1))
    rw [unit,unit] at sum
    rw [Nat.mul_add 2, Nat.add_add_add_comm, sum, ← Nat.mul_add,eq, Nat.mul_add 2,
      Nat.add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]

theorem midpoint {w a b : Nat} (lo : a < b) (hi : b < 2^w) :
    half w a b = (a+b)/2 ∧ a ≤ half w a b ∧ half w a b < b := by
  have eq := split_sum (Nat.lt_trans lo hi) hi
  have e : half w a b = (a+b)/2 := by
    rw [← eq,Nat.add_comm,Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.add_comm]; rfl
  rw [e]
  exact ⟨rfl,(Nat.le_div_iff_mul_le (by decide)).mpr (by
    rw [Nat.mul_two]; exact Nat.add_le_add_left (Nat.le_of_lt lo) _),
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_two]; exact Nat.add_lt_add_right lo _)⟩

-- Rewrite a term only at the conclusion of an independently proved
-- equation. Missing rewrites leave the instruction result unchanged.
def reduce (g : Laws) (x : E) : {y : E // ∀ r, Valid g r → x.eval r.env = y.eval r.env} :=
  match query g (fun | .same a b => if x = a then some b else none | _ => none) (.same x) with
  | none => ⟨x,fun _ _ => rfl⟩
  | some h => ⟨h.val,h.property⟩

def predOp (t : Integer) (k : Nat) (x y : E) :
    Build fun z : E => ∀ ρ, BIR.Generic.plain t k (x.eval ρ) (y.eval ρ) = some (z.eval ρ) :=
  if h : k = 24 ∧ t.signed = false ∧ x.hi < t.modulus ∧ y.hi < t.modulus then
    some ⟨eqz (E.make .lt y x),by
      intro ρ
      have e := eqz_bool ρ (x := E.make .lt y x) (b := decide (y.eval ρ < x.eval ρ))
        (E.make_eval ..)
      simp [BIR.Generic.plain,h.1,guard,E.small ρ h.2.2.1,E.small ρ h.2.2.2,
        Integer.value,h.2.1,e]
      by_cases a : y.eval ρ < x.eval ρ
      · rw [decide_eq_false (Nat.not_le_of_lt a),decide_eq_true a]; rfl
      · rw [decide_eq_true (Nat.le_of_not_lt a),decide_eq_false a]; rfl⟩
  else binary t k x y

end Oath.Wasm.LLVM.Loops
