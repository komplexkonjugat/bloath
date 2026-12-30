import Oath.Wasm.LLVM.Sound

/- A vector is represented in the existing symbolic machine by four
   scalar expressions in little-endian order. Recognizing that expression
   requires checking every width and the entire packing tree. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (FP bits digit bits_digit bits_range)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Q where
  a : E
  b : E
  c : E
  d : E
  deriving DecidableEq

namespace Q

def splat (x : E) : Q := ⟨x,x,x,x⟩
def map (f : E → E) (x : Q) : Q := ⟨f x.a,f x.b,f x.c,f x.d⟩
def zip (f : E → E → E) (x y : Q) : Q := ⟨f x.a y.a,f x.b y.b,f x.c y.c,f x.d y.d⟩
def atLane (x : Q) : Nat → E | 0 => x.a | 1 => x.b | 2 => x.c | _ => x.d
def eval (ρ : Env) (x : Q) := [x.a.eval ρ,x.b.eval ρ,x.c.eval ρ,x.d.eval ρ]
def ok (x : Q) := decide (x.a.hi < 2^32 ∧ x.b.hi < 2^32 ∧ x.c.hi < 2^32 ∧ x.d.hi < 2^32)
def pair (x y : E) := E.bin (.add 128) x (.bin (.mul 128) (.num (2^32)) y)
def raw (x : Q) := pair x.a (pair x.b (pair x.c x.d))

def parse (e : E) : Build fun x : Q => x.raw = e ∧ x.ok :=
  match h : e with
  | .bin _ a (.bin _ _ (.bin _ b (.bin _ _ (.bin _ c (.bin _ _ d))))) =>
    let x := Q.mk a b c d
    if eq : x.raw = e ∧ x.ok then some ⟨x,eq.1.trans h,eq.2⟩ else none
  | _ => none

variable {x : Q}

theorem small (ρ : Env) (h : x.ok) :
    x.a.eval ρ < 2^32 ∧ x.b.eval ρ < 2^32 ∧ x.c.eval ρ < 2^32 ∧ x.d.eval ρ < 2^32 := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  exact ⟨E.small ρ a,E.small ρ b,E.small ρ c,E.small ρ d⟩

theorem fit (ρ : Env) (h : x.ok) : (x.eval ρ).all (· < 2^32) := by
  obtain ⟨a,b,c,d⟩ := small ρ h
  simp [eval,a,b,c,d]

theorem combine {u v n : Nat} (a : u < 2^32) (b : v < 2^n) :
    u + 2^32*v < 2^(32+n) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right a _)
    (by rw [Nat.add_comm,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ b)

theorem pair_eval (ρ : Env) {x y : E} (h : x.eval ρ + 2^32*y.eval ρ < 2^128) :
    (pair x y).eval ρ = x.eval ρ + 2^32*y.eval ρ := by
  simp only [pair,E.eval,Op.eval,Nat.add_mod_mod,Nat.mod_eq_of_lt h]

theorem packed (ρ : Env) (h : x.ok) :
    x.raw.eval ρ = pack 32 (x.eval ρ) ∧ x.raw.eval ρ < 2^128 := by
  obtain ⟨a,b,c,d⟩ := small ρ h
  have cd := combine c d
  have bcd := combine b cd
  have all := combine a bcd
  have l := pair_eval (x := x.c) (y := x.d) ρ (Nat.lt_trans cd (by decide))
  have m := pair_eval (x := x.b) (y := pair x.c x.d) ρ (by rw [l]; exact Nat.lt_trans bcd (by decide))
  have r := pair_eval (x := x.a) (y := pair x.b (pair x.c x.d)) ρ (by rw [m,l]; exact all)
  rw [raw,r,m,l]
  exact ⟨by simp [pack,eval,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    Nat.mod_eq_of_lt d],all⟩

theorem head (v : Nat) (vs : List Nat) (h : v < 2^32) :
    laneBits 32 (pack 32 (v::vs)) 0 = v := by
  simp [laneBits,pack,Nat.mod_eq_of_lt h]

theorem tail (v : Nat) (vs : List Nat) (i : Nat) :
    laneBits 32 (pack 32 (v::vs)) (i+1) = laneBits 32 (pack 32 vs) i := by
  have eq : pack 32 (v::vs) / 2^32 = pack 32 vs := by
    change (v%2^32+2^32*pack 32 vs)/2^32 = _
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),Nat.zero_add]
  rw [laneBits,Nat.mul_succ,Nat.add_comm,Nat.pow_add,← Nat.div_div_eq_div_mul,eq]; rfl

theorem four {p : Nat → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) : ∀ i, i < 4 → p i
  | 0,_ => a
  | 1,_ => b
  | 2,_ => c
  | 3,_ => d
  | _n+4,h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left ..) h)

theorem lane (ρ : Env) (h : x.ok) (i : Nat) (lt : i < 4) :
    laneBits 32 (x.raw.eval ρ) i = (x.atLane i).eval ρ := by
  obtain ⟨a,b,c,d⟩ := small ρ h
  rw [(packed ρ h).1,eval]
  revert i
  apply four
  · exact head _ _ a
  · rw [tail,head _ _ b]; rfl
  · rw [tail,tail,head _ _ c]; rfl
  · rw [tail,tail,tail,head _ _ d]; rfl

theorem build (ρ : Env) (h : x.ok) (f : Nat → Nat)
    (eq : ∀ i, i < 4 → f i = (x.atLane i).eval ρ) :
    V128.build 32 f = x.raw.eval ρ := by
  rw [(packed ρ h).1]
  change pack 32 [f 0,f 1,f 2,f 3] = _
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  rfl

theorem digit_lane (v i j : Nat) (h : j < 32) :
    digit (laneBits 32 v i) j = digit v (32*i+j) := by
  rw [laneBits,low_digit _ h,digit,digit,Nat.pow_add,Nat.div_div_eq_div_mul]

theorem band (ρ : Env) {x y : Q} (hx : x.ok) (hy : y.ok) :
    bits (· && ·) 128 (x.raw.eval ρ) (y.raw.eval ρ) =
      (x.zip (E.bin (.band 32)) y).raw.eval ρ := by
  let z := x.zip (E.bin (.band 32)) y
  have hz : z.ok := by
    simp only [z,zip,ok,E.hi,Op.max]
    decide
  apply bits_ext _ _ _ _ (packed ρ hz).2
  intro i hi
  have j := Nat.mod_lt i (by decide : 0 < 32)
  have k : i / 32 < 4 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have eq : 32 * (i / 32) + i%32 = i := Nat.div_add_mod ..
  have key (q : Q) (ok : q.ok) : digit (q.raw.eval ρ) i =
      digit ((q.atLane (i/32)).eval ρ) (i%32) := by rw [← lane ρ ok _ k,digit_lane _ _ _ j,eq]
  have point : ∀ u, u < 4 → z.atLane u = .bin (.band 32) (x.atLane u) (y.atLane u) :=
    four rfl rfl rfl rfl
  rw [key x hx,key y hy,key z hz,point _ k,E.eval,Op.eval,bits_digit,decide_eq_true j,Bool.true_and]

def mask (bit : E) := E.bin (.mul 32) (.num (2^32-1)) bit
def choose (bit v : E) := E.bin (.band 32) (mask bit) v

theorem choose_eval (ρ : Env) {bit v : E} (h : bit.eval ρ < 2) (hv : v.eval ρ < 2^32) :
    (choose bit v).eval ρ = if bit.eval ρ = 1 then v.eval ρ else 0 := by
  simp only [choose,mask,E.eval,Op.eval]
  have val := Nat.mod_two_eq_zero_or_one (bit.eval ρ)
  rw [Nat.mod_eq_of_lt h] at val
  rcases val with z|o
  · rw [z,ite_eq_right (by decide : 0 ≠ 1),Nat.mul_zero,Nat.zero_mod]
    apply bits_ext _ _ _ _ (by decide)
    intro i _
    simp [digit]
  · rw [o,ite_eq_left rfl,Nat.mul_one,Nat.mod_eq_of_lt (by decide : 2^32-1 < 2^32)]
    apply bits_ext _ _ _ _ hv
    intro i hi
    rw [ones _ _ hi,Bool.true_and]

end Q
end Oath.Wasm.LLVM.Optimized
