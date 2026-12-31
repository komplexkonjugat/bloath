import Oath.Wasm.LLVM.Optimized.Vector

/- Keep one group of replies per instruction. Swapping the two inputs
   of one commutative operation preserves its canonical encoding. This
   does not authorize reassociation or skipping a rounding point. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (FP Produced Paired)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

theorem add_swap (f : FP) (a b : Bool) (x y : Nat) :
    f.add a b x y = f.add b a y x := by
  simp only [FP.add]
  by_cases hx : x = f.infinity
  · subst x
    by_cases hy : y = f.infinity
    · subst y; cases a <;> cases b <;> simp
    · simp [hy,Ne.symm hy]
  by_cases hy : y = f.infinity
  · subst y; simp [hx,Ne.symm hx]
  simp only [hx,hy,or_self,ite_false]
  by_cases same : a = b
  · subst a; simp [Nat.add_comm]
  rw [ite_eq_right same,ite_eq_right (Ne.symm same)]
  rcases Nat.lt_trichotomy (f.units x) (f.units y) with l|e|g
  · simp [Nat.ne_of_lt l,Ne.symm (Nat.ne_of_lt l),l,Nat.not_lt_of_ge (Nat.le_of_lt l)]
  · simp [e]
  · simp [Nat.ne_of_lt g,Ne.symm (Nat.ne_of_lt g),g,Nat.not_lt_of_ge (Nat.le_of_lt g)]

theorem swap (f : FP) (x y : Nat) (h : k = 16 ∨ k = 18) :
    f.binary k x y = f.binary k y x := by
  have eq : (f.negative x != f.negative y) = (f.negative y != f.negative x) := by
    cases f.negative x <;> cases f.negative y <;> rfl
  rcases h with rfl|rfl
  · simp only [FP.binary,show ¬21 ≤ 16 by decide,ite_false]
    rw [add_swap]
    simp only [or_comm]
  · simp only [FP.binary,show ¬21 ≤ 18 by decide,ite_false,eq,FP.mul]
    simp only [or_comm,Nat.mul_comm]

theorem subtraction (f : FP) (x y : Nat) :
    f.binary 17 x y = f.binary 16 x (f.negate y) := by
  have small := f.mag_lt y
  have signs (b : Bool) : f.negative (f.sign b (f.mag y)) = b ∧
      f.mag (f.sign b (f.mag y)) = f.mag y := by
    cases b
    · exact ⟨decide_eq_false (Nat.not_le.mpr small),Nat.mod_eq_of_lt small⟩
    · exact ⟨decide_eq_true (Nat.le_add_right ..),(Nat.add_mod_left ..).trans (Nat.mod_eq_of_lt small)⟩
  simp only [FP.binary,FP.negate,(signs _).1,(signs _).2,
    show ¬21 ≤ 17 by decide,show ¬21 ≤ 16 by decide,ite_false]

def align (f : FP) (k : Nat) (x y z : E) :
    Check (∀ ρ, f.binary k (x.eval ρ) (y.eval ρ) = z.eval ρ) :=
  if h : z = .bin (.fp f k) x y then some ⟨by subst z; intro; rfl⟩
  else if h : (k = 16 ∨ k = 18) ∧ z = .bin (.fp f k) y x then
    some ⟨by intro ρ; rw [h.2]; exact swap _ _ _ h.1⟩
  else match y with
  | .num b =>
    if h : k = 17 ∧ z = .bin (.fp f 16) x (.num (f.negate b)) then
      some ⟨by intro ρ; rw [h.1,h.2]; exact subtraction ..⟩
    else none
  | _ => none

def sample (f : FP) (k : Nat) (x y : E) (r : Fact) :
    Build fun z : E => ∀ ρ, r.holds ρ →
      Produced f (f.binary k (x.eval ρ) (y.eval ρ)) (z.eval ρ) :=
  match r with
  | .produced g v i => do
    if h : f = g then
      let a ← align f k x y v
      return ⟨.reply f i,by
        intro ρ ok
        rw [a.down,h]
        exact ok⟩
    else none
  | _ => none

-- A reduction is a rounded left fold, without a zero seed. Payloads
-- chosen at intermediate adds disappear into the next arithmetic NaN.
theorem carry (f : FP) {x y z : Nat} (h : Produced f x y)
    (next : Produced f (f.binary 16 y a) z) : Produced f (f.binary 16 x a) z := by
  rcases h with rfl|⟨rfl,_,high⟩
  · exact next
  · have nan {v} (bad : f.infinity < f.mag v) : f.binary 16 v a = f.nan := by
      simp [FP.binary,bad]
    rw [nan (by cases f <;> decide)]
    rw [nan (Nat.lt_of_lt_of_le (by cases f <;> decide) high)] at next
    exact next

abbrev Groups := List Facts
def Holds (g : Groups) (ρ : Env) := TrueAt g.flatten ρ

theorem split {g : Groups} {r : Facts} (h : Holds (r::g) ρ) : TrueAt r ρ ∧ Holds g ρ :=
  ⟨fun _ m => h _ (List.mem_append_left _ m),fun _ m => h _ (List.mem_append_right _ m)⟩

def scalar (g : Groups) (f : FP) (k : Nat) (x y : E) :
    Build fun r : E × Groups => ∀ ρ, Holds g ρ →
      Produced f (f.binary k (x.eval ρ) (y.eval ρ)) (r.1.eval ρ) ∧ Holds r.2 ρ :=
  match g with
  | [r]::rs => do
    let z ← sample f k x y r
    return ⟨(z.val,rs),fun ρ h => ⟨z.property ρ ((split h).1 _ (.head _)),(split h).2⟩⟩
  | _ => none

def vector (g : Groups) (k : Nat) (x y : Q) :
    Build fun r : Q × Groups => ∀ ρ, Holds g ρ →
      Paired (Produced .f32) ((x.eval ρ).zipWith (FP.f32.binary k) (y.eval ρ)) (r.1.eval ρ) ∧
        Holds r.2 ρ :=
  match g with
  | [a,b,c,d]::rs => do
    let u ← sample .f32 k x.a y.a a
    let v ← sample .f32 k x.b y.b b
    let w ← sample .f32 k x.c y.c c
    let z ← sample .f32 k x.d y.d d
    return ⟨(⟨u.val,v.val,w.val,z.val⟩,rs),by
      intro ρ ok
      obtain ⟨t,tail⟩ := split ok
      exact ⟨.cons (u.property ρ (t _ (.head _))) (.cons (v.property ρ (t _ (.tail _ (.head _))))
        (.cons (w.property ρ (t _ (.tail _ (.tail _ (.head _)))))
          (.cons (z.property ρ (t _ (.tail _ (.tail _ (.tail _ (.head _)))))) .nil))),tail⟩⟩
  | _ => none

def reduce (g : Groups) (x : Q) :
    Build fun r : E × Groups => ∀ ρ, Holds g ρ →
      ∃ a, BIR.Generic.Simd.reduceAdd .f32 (x.eval ρ) = some a ∧
        Produced .f32 a (r.1.eval ρ) ∧ Holds r.2 ρ := do
  let ab ← scalar g .f32 16 x.a x.b
  let abc ← scalar ab.val.2 .f32 16 ab.val.1 x.c
  let sum ← scalar abc.val.2 .f32 16 abc.val.1 x.d
  return ⟨sum.val,by
    intro ρ ok
    obtain ⟨u,tail⟩ := ab.property ρ ok
    obtain ⟨v,tail⟩ := abc.property ρ tail
    obtain ⟨w,tail⟩ := sum.property ρ tail
    exact ⟨_,rfl,carry _ (carry _ u v) w,tail⟩⟩

end Oath.Wasm.LLVM.Optimized
