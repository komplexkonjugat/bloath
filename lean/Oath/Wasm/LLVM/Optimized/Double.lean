import Oath.Wasm.LLVM.Optimized.Select

namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (FP bits digit Produced)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure D where
  a : E
  b : E
  deriving DecidableEq

namespace D

def splat (x : E) := D.mk x x
def eval (ρ : Env) (x : D) := [x.a.eval ρ,x.b.eval ρ]
def atLane (x : D) (i : Nat) := if i = 0 then x.a else x.b
def ok (x : D) := decide (x.a.hi < 2^64 ∧ x.b.hi < 2^64)
def raw (x : D) := E.bin (.add 128) x.a (.bin (.mul 128) (.num (2^64)) x.b)
def arith (x y : D) (k : Nat) := D.mk (.bin (.fp .f64 k) x.a y.a) (.bin (.fp .f64 k) x.b y.b)
def masks (x : D) := D.mk (expand 64 x.a) (expand 64 x.b)
def andLanes (x y : D) := D.mk (.bin (.band 64) x.a y.a) (.bin (.band 64) x.b y.b)
def mix (m x y : D) := D.mk (blend 64 m.a x.a y.a) (blend 64 m.b x.b y.b)
def constant (n : Nat) := D.mk (.num (laneBits 64 n 0)) (.num (laneBits 64 n 1))

variable {x : D}
theorem small (ρ : Env) (ok : x.ok) : x.a.eval ρ < 2^64 ∧ x.b.eval ρ < 2^64 :=
  ⟨E.small ρ (of_decide_eq_true ok).1,E.small ρ (of_decide_eq_true ok).2⟩

theorem fit (ρ : Env) (ok : x.ok) : (x.eval ρ).all (· < 2^64) := by
  obtain ⟨a,b⟩ := small ρ ok
  simp [eval,a,b]

theorem packed (ρ : Env) (ok : x.ok) :
    x.raw.eval ρ = x.a.eval ρ + 2^64*x.b.eval ρ ∧ x.raw.eval ρ < 2^128 := by
  obtain ⟨a,b⟩ := small ρ ok
  have lt : x.a.eval ρ + 2^64*x.b.eval ρ < 2^128 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right a _) (by
      rw [Nat.add_comm,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ b)
  simp only [raw,E.eval,Op.eval,Nat.add_mod_mod,Nat.mod_eq_of_lt lt,lt,and_self]

def parse (e : E) : Build fun x : D => x.ok ∧ ∀ ρ, e.eval ρ % 2^128 = x.raw.eval ρ :=
  match e with
  | .num n =>
    let d := constant n
    if h : d.ok ∧ n % 2^128 = d.raw.eval blank then some ⟨d,h.1,fun _ => h.2⟩ else none
  | .bin op a (.bin op' v b) =>
    let d := D.mk a b
    if h : d.ok ∧ .bin op a (.bin op' v b) = d.raw then
      some ⟨d,h.1,by intro ρ; rw [h.2,Nat.mod_eq_of_lt (packed ρ h.1).2]⟩
    else none
  | _ => none

theorem two {p : Nat → Prop} (a : p 0) (b : p 1) : ∀ i, i < 2 → p i
  | 0,_ => a
  | 1,_ => b
  | _+2,h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left ..) h)

theorem lane (ρ : Env) (ok : x.ok) (i : Nat) (lt : i < 2) :
    laneBits 64 (x.raw.eval ρ) i = (x.atLane i).eval ρ := by
  obtain ⟨a,b⟩ := small ρ ok
  rw [(packed ρ ok).1]
  revert i
  apply two
  · simp [laneBits,atLane,Nat.mod_eq_of_lt a]
  · change ((x.a.eval ρ + 2^64*x.b.eval ρ)/2^64)%2^64 = x.b.eval ρ
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt a,Nat.zero_add,Nat.mod_eq_of_lt b]

theorem build (ρ : Env) (ok : x.ok) (f : Nat → Nat)
    (eq : ∀ i, i < 2 → f i = (x.atLane i).eval ρ) : V128.build 64 f = x.raw.eval ρ := by
  obtain ⟨a,b⟩ := small ρ ok
  change pack 64 [f 0,f 1] = _
  rw [eq 0 (by decide),eq 1 (by decide),(packed ρ ok).1]
  simp [pack,atLane,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

theorem arith_eval (ρ : Env) {x y : D} (hx : x.ok) (hy : y.ok) (k : Nat) :
    V128.build 64 (fun i => FP.f64.binary k (laneBits 64 (x.raw.eval ρ) i)
      (laneBits 64 (y.raw.eval ρ) i)) = (arith x y k).raw.eval ρ := by
  apply build ρ (by simp only [arith,ok,E.hi,Op.max]; decide)
  intro i hi
  rw [lane ρ hx _ hi,lane ρ hy _ hi]
  revert i
  exact two rfl rfl

theorem cmp_eval (ρ : Env) {x y : D} (hx : x.ok) (hy : y.ok) (k : Nat) (h : 21 ≤ k) :
    V128.build 64 (fun i => if FP.f64.predicate k (laneBits 64 (x.raw.eval ρ) i)
      (laneBits 64 (y.raw.eval ρ) i) then 2^64-1 else 0) = (arith x y k).masks.raw.eval ρ := by
  apply build ρ (by simp only [masks,arith,expand,ok,E.hi,Op.max]; decide)
  intro i hi
  rw [lane ρ hx _ hi,lane ρ hy _ hi]
  revert i
  exact two (cmp_mask ρ .f64 k h _ _) (cmp_mask ρ .f64 k h _ _)

theorem digit_lane (v i j : Nat) (h : j < 64) :
    digit (laneBits 64 v i) j = digit v (64*i+j) := by
  rw [laneBits,low_digit _ h,digit,digit,Nat.pow_add,Nat.div_div_eq_div_mul]

theorem band (ρ : Env) {x y : D} (hx : x.ok) (hy : y.ok) :
    bits (· && ·) 128 (x.raw.eval ρ) (y.raw.eval ρ) = (x.andLanes y).raw.eval ρ := by
  have hz : (x.andLanes y).ok := by simp only [andLanes,ok,E.hi,Op.max]; decide
  apply bits_ext _ _ _ _ (packed ρ hz).2
  intro i hi
  have j := Nat.mod_lt i (by decide : 0 < 64)
  have k : i / 64 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have key (q : D) (ok : q.ok) : digit (q.raw.eval ρ) i =
      digit ((q.atLane (i/64)).eval ρ) (i%64) := by
    rw [← lane ρ ok _ k,digit_lane _ _ _ j,Nat.div_add_mod]
  have point : ∀ u, u < 2 → (x.andLanes y).atLane u =
      .bin (.band 64) (x.atLane u) (y.atLane u) := two rfl rfl
  rw [key _ hx,key _ hy,key _ hz,point _ k,E.eval,Op.eval,BIR.Generic.bits_digit,
    decide_eq_true j,Bool.true_and]

theorem choose_eval (ρ : Env) {b x : E} (hb : b.eval ρ < 2) (hx : x.eval ρ < 2^64) :
    (E.bin (.band 64) (expand 64 b) x).eval ρ = if b.eval ρ = 1 then x.eval ρ else 0 := by
  refine Eq.trans ?_ (blend_eval ρ 64 hb hx (y := .num 0) (Nat.two_pow_pos 64))
  change bits (· && ·) 64 ((expand 64 b).eval ρ) (x.eval ρ) = _
  apply bits_ext _ _ _ _ (show (blend 64 (expand 64 b) x (.num 0)).eval ρ < 2^64 from
    BIR.Generic.bits_range ..)
  intro i hi
  rw [blend_bit ρ _ _ _ hi]
  cases digit ((expand 64 b).eval ρ) i <;> simp [E.eval,digit]

theorem mixed (ρ : Env) {x y m : D} (hx : x.ok) (hy : y.ok) (hm : m.ok) :
    bits (· && ·) 128 (x.raw.eval ρ) (m.raw.eval ρ) +
    bits (fun b t => b && !t) 128 (y.raw.eval ρ) (m.raw.eval ρ) = (mix m x y).raw.eval ρ := by
  have hz : (mix m x y).ok := by simp only [mix,blend,ok,E.hi,Op.max]; decide
  apply bitselect (packed ρ hz).2
  intro i hi
  have j := Nat.mod_lt i (by decide : 0 < 64)
  have k : i / 64 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have key (q : D) (ok : q.ok) : digit (q.raw.eval ρ) i =
      digit ((q.atLane (i/64)).eval ρ) (i%64) := by
    rw [← lane ρ ok _ k,digit_lane _ _ _ j,Nat.div_add_mod]
  have point : ∀ u, u < 2 → (mix m x y).atLane u =
      blend 64 (m.atLane u) (x.atLane u) (y.atLane u) := two rfl rfl
  rw [key _ hz,key _ hm,key _ hx,key _ hy,point _ k,blend_bit ρ _ _ _ j]

def answers (i : Nat) := D.mk (.reply .f64 (i+1)) (.reply .f64 i)
def facts (x : D) (i : Nat) : Facts := [.produced .f64 x.a (i+1),.produced .f64 x.b i]
def space (x : D) (u : W) (Γ : Facts) (i : Nat) :=
  x.ok && Γ.all (Fact.fresh i) && u.fresh i && x.b.fresh i && x.a.fresh i &&
    (.produced .f64 x.b i::Γ).all (Fact.fresh (i+1)) && u.fresh (i+1) && x.a.fresh (i+1)

theorem extend {u : W} {Γ : Facts} {ρ : Env} {i a : Nat}
    (h : x.space u Γ i) (ok : TrueAt Γ ρ) (choice : Productions .f64 .v128 (x.raw.eval ρ) a) :
    ∃ σ, σ.arg = ρ.arg ∧ TrueAt (x.facts i ++ Γ) σ ∧
      (u.push ⟨.v128,(answers i).raw⟩).eval σ = (u.cursor ρ).push (word .v128 a) := by
  simp only [space,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨raw,old⟩,s⟩,b⟩,l⟩,rest⟩,t⟩,r⟩ := h
  have first : Produced .f64 (laneBits 64 (x.raw.eval ρ) 0) (laneBits 64 a 0) := choice.2 0 (by decide)
  have second : Produced .f64 (laneBits 64 (x.raw.eval ρ) 1) (laneBits 64 a 1) := choice.2 1 (by decide)
  rw [lane ρ raw 0 (by decide)] at first
  rw [lane ρ raw 1 (by decide)] at second
  let τ := E.extend ρ i (laneBits 64 a 1)
  let σ := E.extend τ (i+1) (laneBits 64 a 0)
  have left : Produced .f64 (x.a.eval τ) (laneBits 64 a 0) := by
    rw [E.stable ρ i _ l]; exact first
  have valid := (ok.extend old b (Nat.mod_lt _ (by decide)) second).extend rest r
    (Nat.mod_lt _ (by decide)) left
  refine ⟨σ,rfl,valid,?_⟩
  have fit : (answers i).ok := by simp only [answers,D.ok,E.hi]; decide
  have eq : (answers i).raw.eval σ = a := by
    rw [(packed σ fit).1]
    have high : a/2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr choice.1
    simp only [answers,σ,τ,E.eval,E.extend,FP.width,laneBits,Nat.succ_ne_self,ite_false,ite_true,
      Nat.mod_mod,Nat.mul_one,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt high,Nat.mod_add_div]
  change (u.cursor σ).push (word .v128 ((answers i).raw.eval σ)) = _
  rw [eq,W.stable τ _ _ t,W.stable ρ _ _ s]

end D
end Oath.Wasm.LLVM.Optimized
