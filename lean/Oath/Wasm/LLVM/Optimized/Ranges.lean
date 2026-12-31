import Oath.Wasm.LLVM.Loops.Sound

/- Split on a comparison in the program, retaining the whole interval on
   each arm. The arguments remain symbolic. In this integer fragment the
   second bank of the valuation names successive logical shifts of the
   first word. Its values are fixed by the argument, never by a hint. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (bits)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Cut where
  x : E
  n : Nat
  below : Bool

abbrev Cuts := List Cut

def input (ρ : Env) := {ρ with answer := fun j => (ρ.arg 0 % 2^32) / 2^j}

def On (g : Cuts) (ρ : Env) :=
  (∀ i, ρ.answer i = (ρ.arg 0 % 2^32) / 2^i) ∧
    ∀ c ∈ g, decide (c.x.eval ρ < c.n) = c.below

theorem On.cut (ok : On g ρ) (x : E) (n : Nat) :
    On (⟨x,n,decide (x.eval ρ < n)⟩::g) ρ := by
  exact ⟨ok.1,by intro c h; rcases List.mem_cons.mp h with rfl|m; exact rfl; exact ok.2 _ m⟩

structure Interval where
  lo : Nat
  hi : Nat

def Interval.has (r : Interval) (v : Nat) := r.lo ≤ v ∧ v ≤ r.hi

def Range (g : Cuts) (x : E) (r : Interval) := ∀ ρ, On g ρ → r.has (x.eval ρ)

def refineRange (x : E) (r : Interval) : (g : Cuts) →
    {s : Interval // ∀ ρ, On g ρ → r.has (x.eval ρ) → s.has (x.eval ρ)}
  | [] => ⟨r,fun _ _ => id⟩
  | c::cs =>
    let b := refineRange x r cs
    if h : c.x = x then
      ⟨if c.below then ⟨b.val.lo,min b.val.hi (c.n-1)⟩ else ⟨max b.val.lo c.n,b.val.hi⟩,by
        intro ρ ok v
        have t := ok.2 c (.head _)
        rw [h] at t
        have z := b.property ρ ⟨ok.1,fun _ e => ok.2 _ (.tail _ e)⟩ v
        cases eq : c.below <;> rw [eq] at t
        · exact ⟨Nat.max_le.mpr ⟨z.1,Nat.le_of_not_lt (of_decide_eq_false t)⟩,z.2⟩
        · exact ⟨z.1,Nat.le_min.mpr ⟨z.2,Nat.le_sub_one_of_lt (of_decide_eq_true t)⟩⟩⟩
    else ⟨b.val,fun ρ ok => b.property ρ ⟨ok.1,fun _ e => ok.2 _ (.tail _ e)⟩⟩

theorem shifted (ok : On g ρ) (j : Nat) :
    (E.reply .f32 j).eval ρ = (ρ.arg 0 % 2^32) / 2^j := by
  have lt := Nat.mod_lt (ρ.arg 0) (Nat.two_pow_pos 32)
  rw [E.eval,ok.1]
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr
    (Nat.lt_of_lt_of_le lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j))))

def right (g : Cuts) (x : E) (n : Nat) :
    Build fun z : E => ∀ ρ, On g ρ → x.eval ρ / 2^n = z.eval ρ :=
  match x with
  | .num a => some ⟨.num (a/2^n),fun _ _ => rfl⟩
  | .param 32 0 => some ⟨.reply .f32 n,fun _ ok => (shifted ok n).symm⟩
  | .reply .f32 i => some ⟨.reply .f32 (i+n),by
    intro ρ ok; rw [shifted ok,shifted ok,Nat.div_div_eq_div_mul,Nat.pow_add]⟩
  | _ => none

theorem minus {a b w : Nat} (raw : a < 2^w) (lo : b ≤ a) :
    (a + (2^w-b)) % 2^w = a-b := by
  rw [← Nat.add_sub_assoc (Nat.le_trans lo (Nat.le_of_lt raw)),Nat.add_comm,
    Nat.add_sub_assoc lo,Nat.add_mod_left,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) raw)]

def simpleRange (g : Cuts) (x : E) : {r : Interval // Range g x r} :=
  let base : {r : Interval // Range g x r} := match x with
    | .num n => ⟨⟨n,n⟩,fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    | .reply .f32 i => ⟨⟨0,(2^32-1)/2^i⟩,by
      intro ρ ok; rw [shifted ok]; exact ⟨Nat.zero_le _,Nat.div_le_div_right
        (Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 32)))⟩⟩
    | e => ⟨⟨0,e.hi⟩,fun ρ _ => ⟨Nat.zero_le _,e.bound ρ⟩⟩
  let b := refineRange x base.val g
  ⟨b.val,fun ρ ok => b.property ρ ok (base.property ρ ok)⟩

def range (g : Cuts) (x : E) : {r : Interval // Range g x r} :=
  match x with
  | .bin (.add w) a (.num b) =>
    let e := E.bin (.add w) a (.num b)
    let u := simpleRange g a
    let d := 2^w-b
    let r : Interval := ⟨u.val.lo-d,u.val.hi-d⟩
    if h : b ≤ 2^w ∧ d ≤ u.val.lo ∧ u.val.hi < 2^w then
      let v := refineRange e r g
      ⟨v.val,by
        intro ρ ok
        apply v.property ρ ok
        obtain ⟨lo,hi⟩ := u.property ρ ok
        have eq := minus (Nat.lt_of_le_of_lt hi h.2.2) (Nat.le_trans h.2.1 lo)
        unfold d at eq
        rw [Nat.sub_sub_self h.1] at eq
        rw [show e.eval ρ = _ from eq]
        exact ⟨Nat.sub_le_sub_right lo _,Nat.sub_le_sub_right hi _⟩⟩
    else simpleRange g e
  | a => simpleRange g a

def below (g : Cuts) (x : E) (n : Nat) :
    Build fun b => ∀ ρ, On g ρ → decide (x.eval ρ < n) = b :=
  let r := range g x
  if h : r.val.hi < n then some ⟨true,fun ρ ok =>
    decide_eq_true (Nat.lt_of_le_of_lt (r.property ρ ok).2 h)⟩
  else if h : n ≤ r.val.lo then some ⟨false,fun ρ ok =>
    decide_eq_false (Nat.not_lt_of_ge (Nat.le_trans h (r.property ρ ok).1))⟩
  else none

def limit (g : Cuts) (x : E) (n : Nat) : Check (∀ ρ, On g ρ → x.eval ρ < n) :=
  let r := range g x
  if h : r.val.hi < n then some ⟨fun ρ ok => Nat.lt_of_le_of_lt (r.property ρ ok).2 h⟩ else none

def decideTest (g : Cuts) : (x : E) → Build fun b => ∀ ρ, On g ρ → taken (x.eval ρ) = b
  | .num a => some ⟨taken a,fun _ _ => rfl⟩
  | .bin .lt a (.num n) => do
    let b ← below g a n
    return ⟨b.val,by
      intro ρ ok; rw [E.eval,Op.eval,E.eval,b.property ρ ok]; cases b.val <;> rfl⟩
  | .bin .lt (.num n) a => do
    let b ← below g a (n+1)
    return ⟨!b.val,by
      intro ρ ok
      rw [E.eval,Op.eval,E.eval,← b.property ρ ok]
      by_cases h : a.eval ρ ≤ n
      · rw [decide_eq_true (Nat.lt_succ_of_le h),decide_eq_false (Nat.not_lt_of_ge h)]; rfl
      · rw [decide_eq_false (mt Nat.le_of_lt_succ h),decide_eq_true (Nat.lt_of_not_ge h)]; rfl⟩
  | .bin .eq a (.num 0) => do
    let b ← decideTest g a
    return ⟨!b.val,by
      intro ρ ok
      rw [E.eval,Op.eval,E.eval,← b.property ρ ok]
      by_cases h : a.eval ρ = 0
      · rw [h]; rfl
      · rw [decide_eq_false h,taken,taken,decide_eq_true h]; rfl⟩
  | _ => none

-- A private byte array is a persistent expression, so a copy preserves
-- the pre-write contents even when the source subsequently changes.
structure Buffer where
  len : Nat
  get : E → E
  data : Env → Nat → Nat
  correct : ∀ i ρ, (get i).eval ρ = data ρ (i.eval ρ)
  fit : ∀ j, (get j).hi < 256
  zero : Bool
  cleared : zero → ∀ ρ j, data ρ j = 0

def Buffer.fill (n : Nat) (x : E) (raw : x.hi < 256) : Buffer :=
  ⟨n,fun _ => x,fun ρ _ => x.eval ρ,fun _ _ => rfl,fun _ => raw,
    decide (x = .num 0),by intro h ρ j; rw [of_decide_eq_true h]; rfl⟩

def Buffer.save (b : Buffer) (i x : E) (raw : x.hi < 256) : Buffer :=
  ⟨b.len,fun j => if j = i then x else
    let c := E.make .eq j i
    E.bin (.add 8) (E.make (.mul 8) c x) (E.make (.mul 8) (Loops.eqz c) (b.get j)),
     fun ρ => BIR.storeByte (b.data ρ) (i.eval ρ) (x.eval ρ),by
       intro j ρ
       split
       · next eq => simp [eq,BIR.storeByte]
       simp only [Loops.eqz,E.make_eval,Op.eval,E.eval,BIR.storeByte]
       have small := E.small ρ (b.fit j)
       by_cases h : j.eval ρ = i.eval ρ
       · simp [h,Nat.mod_eq_of_lt (E.small ρ raw)]
       · rw [b.correct] at small
         simp [h,small,b.correct],by
       intro j; split
       · exact raw
       · exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide),
     false,fun h => nomatch h⟩

end Oath.Wasm.LLVM.Optimized
