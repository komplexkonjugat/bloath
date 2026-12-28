import Oath.BIR.Generic.SafetyFloat

/- A lane fact records the shape and, optionally, that at least one
   lane is NaN. Only a reduction performing an addition may turn that
   fact into the interval for a quiet result. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

theorem nan_fold (f : FP) (bad : HasNaN f (a::b::xs)) :
    (b::xs).foldl (f.binary 16) a = f.nan := by
  induction xs generalizing a b with
  | nil =>
    obtain ⟨x,mem,high⟩ := bad
    change f.binary 16 a b = f.nan
    apply nan_binary f (by decide)
    rcases List.mem_cons.mp mem with rfl|tail
    · exact .inl high
    · obtain rfl := List.mem_singleton.mp tail; exact .inr high
  | cons c xs ih =>
    apply ih
    obtain ⟨x,mem,high⟩ := bad
    have first (either : f.infinity < f.mag a ∨ f.infinity < f.mag b) :
        f.infinity < f.mag (f.binary 16 a b) := by
      rw [nan_binary f (by decide) either]
      cases f <;> decide
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,.head _,first (.inl high)⟩
    rcases List.mem_cons.mp tail with rfl|rest
    · exact ⟨_,.head _,first (.inr high)⟩
    · exact ⟨_,.tail _ rest,high⟩

theorem nan_lanes (paired : Paired Interval.Mem is xs)
    (bad : is.any (isNaN f)) : HasNaN f xs := by
  induction paired with
  | nil => contradiction
  | cons live _ ih =>
    rcases Bool.or_eq_true_iff.mp bad with here|later
    · exact ⟨_,.head _,isNaN_sound live here⟩
    obtain ⟨x,mem,high⟩ := ih later
    exact ⟨x,.tail _ mem,high⟩

theorem tabulate (xs : List Nat) : (List.range xs.length).map (sliceWord xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    exact congrArg (List.cons x) ih

inductive Output where
  | data (i : Info)
  | word (range : Interval)

def Output.Valid (v : Datum) : Output → Prop
  | .data i => i.Holds v
  | .word j => ∃ x, v = .word x ∧ j.Mem x

def Output.apply (a : Facts) (d : Loc) (kill : Option Loc) (z : Interval) : Output → Option Facts
  | .data i => if z = ⟨0,0⟩ then some (a.put ⟨d,kill,none⟩ i) else none
  | .word j => if j.within z then some (a.setWord ⟨d,kill,none⟩ z) else none

variable {a b : Facts} {s : State} {w : World} {t : Simd} {op : Simd.Op} {o : Output}

theorem Output.sound (h : Holds a s m) (ok : o.apply a d kill z = some b)
    (out : o.Valid v) : Holds b (s.write d v kill) m := by
  cases o with
  | data i =>
    simp only [apply] at ok
    split at ok
    · cases ok
      exact h.put (w := ⟨d,kill,none⟩) out rfl (fun _ bad => nomatch bad)
    · contradiction
  | word j =>
    obtain ⟨x,rfl,mem⟩ := out
    simp only [apply] at ok
    split at ok
    · next sub =>
      cases ok
      exact h.setWord (w := ⟨d,kill,none⟩) (Interval.weaken mem sub)
        (fun _ _ bad => nomatch bad) (fun _ bad => nomatch bad)
    · contradiction

def Facts.vector (a : Facts) (t : Simd) (x : Loc) : Option Bool := do
  let .lanes u nan ← a.data x | none
  guard (u = t)
  return nan

theorem Holds.vector (h : Holds a s m) (get : a.vector t x = some flag) :
    ∃ xs, t.read s x = some xs ∧ (flag = true → HasNaN t.format xs) := by
  obtain ⟨i,hit,rest⟩ := Option.bind_eq_some_iff.mp get
  cases i <;> try contradiction
  obtain ⟨_,eq,ok⟩ := Option.bind_eq_some_iff.mp rest
  cases passed eq; cases ok
  obtain ⟨_,read,xs,rfl,shape,bad⟩ := h.values _ _ hit
  exact ⟨xs,Simd.read_iff.mpr ⟨read,shape⟩,bad⟩

def simdResult (a : Facts) (t : Simd) : Simd.Op → Option Output
  | .move x _ => do return .data (.lanes t (← a.vector t x))
  | .fromArray x => do
    let .array width is ← a.data (.reg x) | none
    guard (width = t.format.width ∧ is.length = t.count)
    return .data (.lanes t (is.any (isNaN t.format)))
  | .splat x => do
    let i ← a.base.operand ⟨t.format.width,false⟩ x
    return .data (.lanes t (isNaN t.format i))
  | .binary tag x y => do
    let _ ← a.vector t (.reg x)
    let _ ← a.vector t (.reg y)
    return .data (if 21 ≤ tag then .mask t.count else .lanes t false)
  | .select r x y => do
    guard (a.data (.reg r) = some (.mask t.count))
    let _ ← a.vector t (.reg x)
    let _ ← a.vector t (.reg y)
    return .data (.lanes t false)
  | .reduceAdd x => do
    let flag ← a.vector t (.reg x)
    return .word (if 2 ≤ t.count ∧ flag then quietRange t.format else full ⟨t.format.width,false⟩)

theorem simdResult_sound (h : Holds a s m) (valid : t.valid op)
    (ok : simdResult a t op = some o) :
    ∃ v, t.eval s op = some v ∧ ∀ u, t.Choice op v u → o.Valid u := by
  have vector {u : Datum} (info : t.VectorOf u) : Info.Holds u (.lanes t false) := by
    obtain ⟨xs,eq,shape⟩ := info
    exact ⟨xs,eq,shape,fun bad => nomatch bad⟩
  cases op with
  | move x take =>
    obtain ⟨flag,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨xs,read,bad⟩ := h.vector get
    obtain ⟨frame,shape⟩ := Simd.read_iff.mp read
    refine ⟨_,Simd.move_iff.mpr ⟨valid,xs,frame,shape,rfl⟩,?_⟩
    intro u c
    cases c with
    | same => exact ⟨xs,rfl,shape,bad⟩
    | binary k => contradiction
  | fromArray x =>
    obtain ⟨i,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases i <;> try contradiction
    next width is =>
      obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨rfl,size⟩ := passed guarded
      obtain ⟨_,read,xs,rfl,pairs,small⟩ := h.values _ _ get
      have len := pairs.length_eq.symm.trans size
      have shape : Simd.Words t.format.width t.count xs := ⟨len,small⟩
      have run : t.eval s (.fromArray x) = some (.lanes t.format xs) := by
        apply Simd.fromArray_iff.mpr
        refine ⟨valid,sliceWord xs,?_,?_⟩
        · rw [← len]; exact read
        · rw [← len,tabulate]; exact ⟨⟨rfl,small⟩,rfl⟩
      refine ⟨_,run,?_⟩
      intro u c
      cases c with
      | same => exact ⟨_,rfl,shape,nan_lanes pairs⟩
      | binary k => contradiction
  | splat x =>
    obtain ⟨i,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,live,lt,read⟩ := h.sat.operand get
    refine ⟨_,Simd.splat_iff.mpr ⟨valid,_,read,rfl⟩,?_⟩
    intro u c
    cases c with
    | same =>
      have pos : 0 < t.count ∧ t.count ≤ 64 := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
      refine ⟨_,rfl,⟨List.length_replicate,fun z mem => ?_⟩,fun bad => ?_⟩
      · rw [(List.mem_replicate.mp mem).2]; exact lt
      · exact ⟨_,List.mem_replicate.mpr ⟨Nat.ne_of_gt pos.1,rfl⟩,isNaN_sound live.2 bad⟩
    | binary k => contradiction
  | binary tag x y =>
    obtain ⟨_,left,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨xs,l,_⟩ := h.vector left
    obtain ⟨ys,r,_⟩ := h.vector right
    have run := Simd.binary_iff.mpr ⟨valid,xs,ys,l,r,rfl⟩
    refine ⟨_,run,fun u c => ?_⟩
    have result := c.typed run
    by_cases cmp : 21 ≤ tag <;> simp only [Output.Valid,Simd.Result,cmp,ite_true,ite_false] at result ⊢
    · exact result
    · exact vector result
  | select r x y =>
    obtain ⟨_,mask,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,left,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,read,bits,rfl,shape⟩ := h.values _ _ (passed mask)
    obtain ⟨xs,l,_⟩ := h.vector left
    obtain ⟨ys,r,_⟩ := h.vector right
    have run := Simd.select_iff.mpr ⟨valid,bits,xs,ys,(Simd.mask_roundtrip shape read).1,l,r,rfl⟩
    exact ⟨_,run,fun _ c => vector (c.typed run)⟩
  | reduceAdd x =>
    obtain ⟨flag,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨xs,read,bad⟩ := h.vector get
    have len := (Simd.read_iff.mp read).2.1
    have pos : 0 < t.count ∧ t.count ≤ 64 := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
    cases xs with
    | nil => rw [← len] at pos; exact nomatch pos.1
    | cons a xs =>
      have run := Simd.reduce_iff.mpr ⟨valid,a,xs,read,rfl⟩
      refine ⟨_,run,fun u c => ?_⟩
      obtain ⟨v,rfl,small⟩ := c.typed run
      refine ⟨v,rfl,?_⟩
      split
      · next q =>
        cases xs with
        | nil =>
          have contra := Nat.le_trans q.1 (Nat.le_of_eq len.symm)
          exact False.elim ((by decide : ¬2 ≤ 1) contra)
        | cons b xs =>
          rw [nan_fold t.format (bad q.2)] at c
          cases c with
          | same => exact quiet_mem (.inl rfl)
          | sum _ _ result => exact quiet_mem result
      · exact full_mem (t := ⟨t.format.width,false⟩) small

def simdStep (a : Facts) (d : Loc) (t : Simd) (op : Simd.Op) (z : Interval) : Option Facts := do
  guard (t.valid op)
  let o ← simdResult a t op
  o.apply a d op.kill z

theorem simdStep_sound (h : Holds a s w.memory) (hit : fetch p (point s) = some i)
    (act : i.action = .simd d t op bytes) (ok : simdStep a d t op z = some b) : Next p s w b := by
  obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨o,get,sub⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v,run,good⟩ := simdResult_sound h (passed valid) get
  intro t u step
  obtain ⟨r,c,eq⟩ := (Wide.simd_iff hit act run w).mp step
  cases eq
  exact ⟨rfl,rfl,Output.sound h sub (good r c)⟩

end Oath.BIR.Generic.Safety
