import Oath.X64.NumericScalar

/- A vector home is the exact packed array of its words. Comparisons
   produce one byte per Boolean, including when a mask is copied through
   a slot. No operation reads beyond the active lanes. -/
namespace Oath.X64.Structural.Numeric
open Oath.BIR (Loc)
open Oath.BIR.Generic (FP Site Simd Produced Paired Wide)
open Storage (stride access)
set_option backward.match.sparseCases false

def vector (l : Layout) (loc : Loc) (w n : Nat) : Option Nat := do
  let a ← l.get loc
  guard (a.fmt = .owned w n)
  return a.off

def lane (f : FP) (base i : Nat) := base + i*stride f.width

def store (w off : Nat) := Part.fixed (access true (stride w) 4 4 off)

def packed (n op a b d : Nat) : Asm :=
  let bits := if n == 8 then 0xfc else 0xf8
  let mem := fun op reg off => Part.fixed (vex bits op ⟨2,reg,4⟩ off ⟨0,4,4⟩)
  [mem 0x10 0 a,mem 0x10 1 b,.fixed (vex bits op ⟨3,0,1⟩),mem 0x11 0 d]

def packedSize (t : Simd) := decide (t.format = .f32 ∧ (t.count = 4 ∨ t.count = 8))

def laneOp (t : Simd) (tag a b d : Nat) : Asm :=
  let w := if 21 ≤ tag then 1 else t.format.width
  if packedSize t && tag < 21 then packed t.count (opcode tag) a b d else
    (List.range t.count).flatMap fun i =>
      binary t.format tag (lane t.format a i) (lane t.format b i) ++ [store w (d+i*stride w)]

def selectLane (f : FP) (m a b d i : Nat) : Asm :=
  [.fixed (access false 1 4 4 (m+i)),modReg 0x85 0 0,
   .fixed (access false (stride f.width) 4 4 (lane f b i)),
   .fixed (field (if f = .f64 then [0x48] else []) 0x145 ⟨2,0,4⟩ 0 (lane f a i) ⟨0,4,4⟩),
   store f.width (lane f d i)]

-- Only strict comparisons in the same basic block can use this selector.
-- Recognize both direct registers and Blood's two non-taking reloads of
-- the same two immutable slots on each side of the comparison.
def extremum? (p : Program) (k : Site) (t : Simd) (m a b : Nat) : Option Bool := do
  let prior : Nat → Option BIR.Generic.Action := fun n => do
    guard (n ≤ k.pc)
    return (← BIR.Generic.fetch p.code {k with pc := k.pc-n}).action
  let compare : Nat → Option (Bool × Nat × Nat) := fun n => do
    let .simd (.reg r) u (.binary op x y) _ ← prior n | none
    guard (r = m ∧ t = u ∧ (op = 23 ∨ op = 25))
    return (op == 25,x,y)
  if let some (hi,x,y) := compare 1 then
    guard (a = x ∧ b = y)
    return hi
  let reload : Nat → Nat → Option Nat := fun n reg => do
    let .simd (.reg r) u (.move (.slot slot) false) _ ← prior n | none
    guard (r = reg ∧ t = u)
    return slot
  let (hi,x,y) ← compare 3
  let sx ← reload 5 x
  let sy ← reload 4 y
  let sa ← reload 2 a
  let sb ← reload 1 b
  guard (sx = sa ∧ sy = sb ∧ x ≠ y ∧ a ≠ b ∧ m ≠ a ∧ m ≠ b)
  return hi

def choose (t : Simd) (kind : Option Bool) (m a b d : Nat) : Asm :=
  match kind with
  | some hi =>
    if packedSize t then packed t.count (if hi then 0x5f else 0x5d) a b d else
      (List.range t.count).flatMap fun i =>
        let op := if t.format = .f64 then (Special.extremum hi).field
          else vex 0xf8 (if hi then 0x5f else 0x5d) ⟨3,0,1⟩
        [xmm t.format 0 (lane t.format a i),xmm t.format 1 (lane t.format b i),
          .fixed op,xmm t.format 0 (lane t.format d i) true]
  | none => (List.range t.count).flatMap (selectLane t.format m a b d)

theorem strict_select (f : FP) (hi : Bool) (a b : Nat) :
    GroundVector.extremum f hi a b =
      if f.predicate (if hi then 25 else 23) a b then a else b := by
  unfold GroundVector.extremum
  split
  · next tie =>
    rcases Bool.or_eq_true_iff.mp tie with nan|zeros
    · have h := of_decide_eq_true nan
      cases hi <;> simp only [FP.predicate,ite_eq_left h] <;> rfl
    · cases hi <;> simp [FP.predicate,(Bool.and_eq_true_iff.mp zeros).1,
        (Bool.and_eq_true_iff.mp zeros).2]
  · rfl

theorem select_words (f : FP) (hi : Bool) (xs ys : List Nat) :
    Simd.select (xs.zipWith (f.binary (if hi then 25 else 23)) ys) xs ys =
    xs.zipWith (GroundVector.extremum f hi) ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      rw [List.zipWith_cons_cons,List.zipWith_cons_cons,strict_select]
      unfold Simd.select at ih ⊢
      rw [List.zip_cons_cons,List.zipWith_cons_cons,ih]
      have cmp : f.binary (if hi then 25 else 23) a b =
          (f.predicate (if hi then 25 else 23) a b).toNat := by cases hi <;> rfl
      rw [cmp]
      cases f.predicate (if hi then 25 else 23) a b <;> rfl

-- A packed reply and a list of independent scalar replies have the
-- same per-lane contract. No relation between distinct NaN payloads
-- is assumed, even if the input lanes were identical.
theorem packed_reply {p : Production} (ok : p.Allowed bits) :
    let ids := List.range (p.active/p.format.width)
    Paired (Produced p.format) (ids.map (laneBits p.format.width p.usual))
      (ids.map (laneBits p.format.width bits)) := by
  suffices ∀ ids : List Nat, (∀ i ∈ ids, i < p.active/p.format.width) →
      Paired (Produced p.format) (ids.map (laneBits p.format.width p.usual))
        (ids.map (laneBits p.format.width bits)) from this _ (fun _ h => List.mem_range.mp h)
  intro ids
  induction ids with
  | nil => exact fun _ => .nil
  | cons i ids ih =>
    intro valid
    exact .cons (ok.2 _ (valid _ (.head _))) (ih fun _ mem => valid _ (.tail _ mem))

theorem scalarized {t : Simd} {tag : Nat} (hit : BIR.Generic.fetch code (BIR.Generic.point s) = some ins)
    (act : ins.action = .simd d t (.binary tag x y) bytes)
    (valid : t.valid (.binary tag x y)) (arithmetic : 16 ≤ tag ∧ tag ≤ 19)
    (left : t.read s (.reg x) = some xs) (right : t.read s (.reg y) = some ys)
    (replies : Paired (Produced t.format) (xs.zipWith (t.format.binary tag) ys) zs) :
    Wide code (.run s,w) (.run (s.write d (.lanes t.format zs)),w) := by
  have lt := Nat.not_le_of_lt (Nat.lt_of_le_of_lt arithmetic.2 (by decide : 19 < 21))
  exact .lanes hit act (Simd.binary_iff.mpr ⟨valid,xs,ys,left,right,(ite_eq_right lt).symm⟩)
    (.binary rfl arithmetic replies)

-- Neither a horizontal tree nor a zero-seeded sum. The initial load
-- also specifies the entire singleton case, even for an sNaN.
def reduction (f : FP) (a d n : Nat) : Asm :=
  [xmm f 0 a] ++ (List.range (n-1)).flatMap (fun i =>
    [xmm f 1 (lane f a (i+1)),alu f 16]) ++ [moveBits f.width 0 0 false,save 0 d]

theorem reduction_order (f : FP) (a d n : Nat) :
    reduction f a d (n+1) =
      [xmm f 0 a] ++ (List.range n).flatMap (fun i =>
        [xmm f 1 (lane f a (i+1)),alu f 16]) ++ [moveBits f.width 0 0 false,save 0 d] := rfl

-- Relate every intermediate arithmetic reply to the canonical fold.
-- A quiet accumulator remains a NaN on the next addition.
theorem addition (rel : Produced f a b) (next : Produced f (f.binary 16 b x) y) :
    Produced f (f.binary 16 a x) y := by
  rcases rel with rfl|⟨rfl,q⟩
  · exact next
  have nan (z : Nat) (h : f.infinity < f.mag z) : f.binary 16 z x = f.nan := by
    rw [FP.binary,ite_eq_right (by decide : ¬21 ≤ 16),ite_eq_left (Or.inl h)]
  have lt : f.infinity < f.nan := by cases f <;> decide
  rw [nan _ (Nat.lt_of_lt_of_le lt q.2)] at next
  rw [nan _ (by cases f <;> decide)]
  exact next

inductive Fold (f : FP) : Nat → List Nat → Nat → Prop where
  | nil : Fold f a [] a
  | cons : Produced f (f.binary 16 a x) b → Fold f b xs z → Fold f a (x::xs) z

theorem fold_produced (run : Fold f b xs z) (rel : Produced f a b) :
    Produced f (xs.foldl (f.binary 16) a) z := by
  induction run generalizing a with
  | nil => exact rel
  | cons h _ ih => exact ih (addition rel h)

theorem fold_choice (run : Fold f a xs z) :
    (Simd.mk f (xs.length+1)).Choice (.reduceAdd x)
      (.word (xs.foldl (f.binary 16) a)) (.word z) := by
  cases xs with
  | nil => cases run; exact .same
  | cons => exact .sum rfl (Nat.succ_le_succ (Nat.succ_pos _)) (fold_produced run (.inl rfl))

theorem reduced {t : Simd} (hit : BIR.Generic.fetch code (BIR.Generic.point s) = some ins)
    (act : ins.action = .simd d t (.reduceAdd x) bytes) (valid : t.valid (.reduceAdd x))
    (read : t.read s (.reg x) = some (a::xs)) (run : Fold t.format a xs z) :
    Wide code (.run s,w) (.run (s.write d (.word z)),w) := by
  have count : xs.length+1 = t.count := (Simd.read_iff.mp read).2.1
  have eq : Simd.mk t.format (xs.length+1) = t := by rw [count]
  have choice := fold_choice (x := x) run
  rw [eq] at choice
  exact .lanes hit act (Simd.reduce_iff.mpr ⟨valid,a,xs,read,rfl⟩) choice

def simdOp (p : Program) (l : Layout) (k : Site) (dst : Loc) (t : Simd) (op : Simd.Op) :
    Option Asm := do
  guard (t.valid op)
  let w := t.format.width
  let vec := fun loc => vector l loc w t.count
  let reg := fun i => vec (.reg i)
  let copy := fun src => do
    let _ ← vec src
    let _ ← vec dst
    Storage.copy k 0 (← l.get src) (← l.get dst)
  match op with
  | .move src _ => copy src
  | .fromArray x => copy (.reg x)
  | .splat x =>
    let a ← word l (.reg x) w
    let d ← vec dst
    return load 0 a :: (List.range t.count).map fun i => store w (lane t.format d i)
  | .binary tag x y =>
    let d ← vector l dst (if 21 ≤ tag then 1 else w) t.count
    return laneOp t tag (← reg x) (← reg y) d
  | .select m x y =>
    let mask ← vector l (.reg m) 1 t.count
    return choose t (extremum? p k t m x y) mask (← reg x) (← reg y) (← vec dst)
  | .reduceAdd x => return reduction t.format (← reg x) (← word l dst w) t.count

end Oath.X64.Structural.Numeric
