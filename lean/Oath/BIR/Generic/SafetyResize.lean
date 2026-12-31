import Oath.BIR.Generic.SafetyAccess

/- A resize replaces the owner's length. The old observation remains a
   valid word but loses both links to the slot. The result of a pop is
   another write, so differences mentioning its destination also die. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

variable {s : State} {m : Memory} {a b : Abstract} {i z : Interval}
  {w : World} {ins : Instruction} {slot width : Nat}

def Interval.pushed (i : Interval) : Interval :=
  if i.hi+1 < 2^64 then ⟨i.lo+1,i.hi+1⟩ else full ⟨64,false⟩

def Interval.popped (i : Interval) : Interval := ⟨i.lo-1,i.hi-1⟩
def Interval.truncated (i j : Interval) : Interval := ⟨min i.lo j.lo,min i.hi j.hi⟩

theorem Interval.push_sound (inside : i.Mem n) (size : n+1 < 2^64) : i.pushed.Mem (n+1) := by
  unfold pushed
  split
  · exact ⟨Nat.succ_le_succ inside.1,Nat.succ_le_succ inside.2⟩
  · exact full_mem (t := ⟨64,false⟩) size

theorem Interval.pop_sound (inside : i.Mem n) : i.popped.Mem (n-1) :=
  ⟨Nat.sub_le_sub_right inside.1 _,Nat.sub_le_sub_right inside.2 _⟩

theorem Interval.truncate_sound (x : i.Mem n) (y : j.Mem k) :
    (i.truncated j).Mem (min n k) :=
  ⟨Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) x.1,Nat.le_trans (Nat.min_le_right ..) y.1⟩,
   Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) x.2,Nat.le_trans (Nat.min_le_right ..) y.2⟩⟩

def filled (a : Abstract) (d count width : Nat) (z : Interval) :=
  let w : Write := {dst := .reg d,origin := some (.reg count,0)}
  let next := w.install a none (some ⟨.buf width false,z⟩)
  let live := if d = count then next else next.link (.reg d) (.reg count)
  match a.source (.reg count) with
  | .slot x => live.link (.reg d) (.slot x)
  | .reg _ => live

theorem filled_sound (sat : Satisfies a s m) (size : raw m s (.reg count) < 2^64)
    (range : z.Mem (raw m s (.reg count))) (small : v < 2^width) (d : Nat) :
    Satisfies (filled a d count width z)
      (s.write (.reg d) (.buffer (.word width) (raw m s (.reg count)) (fun _ => .word v))) m := by
  let wr : Write := {dst := .reg d,origin := some (.reg count,0)}
  have eq : wr.Exact m s (raw m s (.reg count)) := by intro x k h; cases h; rfl
  have next := Write.object_sound (w := wr) (b := ⟨.buf width false,z⟩)
    (v := .buffer (.word width) (raw m s (.reg count)) (fun _ => .word v))
    sat eq (.buffer size (fun _ _ => ⟨v,rfl,small⟩)) range
  let base := wr.install a none (some ⟨.buf width false,z⟩)
  have live : Satisfies (if d = count then base else base.link (.reg d) (.reg count))
      (wr.set s (.buffer (.word width) (raw m s (.reg count)) (fun _ => .word v))) m := by
    split
    · exact next
    · next ne =>
      apply next.link
      rw [Write.raw_dst,Write.raw_frame (w := wr) (x := .reg count) ⟨fun h =>
        ne (Loc.reg.inj h.symm),by nofun⟩]
      rfl
  unfold filled
  cases src : a.source (.reg count) with
  | reg => exact live
  | slot x =>
    have same := sat.copies (.reg count)
    rw [src] at same
    apply live.link
    rw [Write.raw_dst,Write.raw_frame (w := wr) (x := .slot x) ⟨by nofun,by nofun⟩]
    exact same.symm

theorem Satisfies.owner (sat : Satisfies a s m) (get : a.object slot (.buf width false) = some i) :
    ∃ n f, Generic.owner s slot width = some (n,f) ∧ n < 2^64 ∧ Words width n f ∧ i.Mem n := by
  obtain ⟨⟨u,read,valid⟩,range⟩ := sat.storage _ _ (object_hit get)
  change Typed m (.slot slot) (.buf width false) u at valid
  cases valid with
  | buffer size cells =>
    rw [raw,read] at range
    exact ⟨_,_,by simp [Generic.owner,read,guard,size],size,cells,range⟩

def resize (a : Abstract) (z : Interval) : Resize → Option Abstract
  | .filled d count src w => do
    let length ← a.operand ⟨64,false⟩ count
    let _ ← a.operand ⟨w,false⟩ src
    if length.within z then some (filled a d count w z) else none
  | .push slot src w => do
    let i ← a.object slot (.buf w false)
    let _ ← a.operand ⟨w,false⟩ src
    if i.pushed.within z then some (replace a (.slot slot) ⟨.buf w false,z⟩) else none
  | .truncate slot len w => do
    let i ← a.object slot (.buf w false)
    let j ← a.operand ⟨64,false⟩ len
    if (i.truncated j).within z then some (replace a (.slot slot) ⟨.buf w false,z⟩) else none

def pop (a : Abstract) (d slot w : Nat) (mode : Bounds) (z : Interval)
    (selected : Bool) : Option Abstract := do
  let i ← a.object slot (.buf w false)
  if (mode = .checked ∨ mode = .proved) ∧ (full ⟨w,false⟩).within z ∧
      (selected = true → 0 < i.lo) then
    let next := replace a (.slot slot) ⟨.buf w false,i.popped⟩
    some (Write.update {dst := .reg d} next z)
  else none

theorem Words.push (cells : Words width n f) (small : v < 2^width) :
    Words width (n+1) (putWord f n v) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact cells.put small n j lt
  · exact ⟨_,ite_eq_left rfl,small⟩

theorem Words.shrink (cells : Words width n f) (le : k ≤ n) : Words width k f :=
  fun j h => cells j (Nat.lt_of_lt_of_le h le)

theorem pop_result (sat : Satisfies a s m) (inside : i.Mem n) (size : n < 2^64)
    (cells : Words width n f) (small : v < 2^width) (sub : (full ⟨width,false⟩).within z)
    (d slot : Nat) :
    let next := replace a (.slot slot) ⟨.buf width false,i.popped⟩
    Post s (Write.update {dst := .reg d} next z) (popState s slot d width n f v,m) := by
  intro next
  have le := Nat.sub_le n 1
  have mid := replace_sound (x := .slot slot) (b := ⟨.buf width false,i.popped⟩) sat
    (.buffer (Nat.lt_of_le_of_lt le size) (cells.shrink le)) (Interval.pop_sound inside)
  have out := (load_result mid small sub d).2.2
  exact ⟨rfl,rfl,out.live,out.relations,out.copies,out.test,out.storage⟩

theorem pop_sound (sat : Satisfies a s w.memory) (act : ins.action = .guard (.bufPop d slot width) mode)
    (ok : pop a d slot width mode z selected = some b) (p : Code) :
    Discharged selected ins.action s w.memory ∧ Follows p w s ins b := by
  obtain ⟨i,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · next allow =>
    cases rest
    obtain ⟨n,f,read,size,cells,inside⟩ := sat.owner h
    apply access_step act (hit := n ≠ 0)
      (fun yes => Nat.ne_of_gt (Nat.lt_of_lt_of_le (allow.2.2 yes) inside.1)) _ p
    constructor
    · intro nonempty
      obtain ⟨v,cell,small⟩ := cells (n-1) (Nat.sub_lt (Nat.pos_of_ne_zero nonempty) (by decide))
      exact ⟨_,by simp [Check.eval,read,nonempty,cell,guard,small],
        pop_result sat inside size cells small allow.2.1 d slot⟩
    · intro empty
      have zero := Decidable.not_not.mp empty
      simp [Check.eval,read,zero]
  · contradiction

theorem post_write (sat : Satisfies a (s.write x v kill) m) : Post s a (s.write x v kill,m) :=
  ⟨rfl,rfl,sat⟩

theorem resize_sound (sat : Satisfies a s w.memory) (act : ins.action = .resize op)
    (ok : resize a z op = some b) (p : Code) : Follows p w s ins b := by
  cases op with
  | filled d count src width =>
    obtain ⟨i,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · next sub =>
      cases rest
      obtain ⟨_,live,size,read⟩ := sat.operand h
      obtain ⟨_,_,small,value⟩ := sat.operand get
      change operand s width src = _ at value
      change operand s 64 count = _ at read
      have good := filled_sound (width := width) sat size (Interval.weaken live.2 sub) small d
      exact .inl ⟨_,_,by simp [execute,act,Resize.eval,read,value],post_write good⟩
    · contradiction
  | push slot src width =>
    obtain ⟨i,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · next sub =>
      cases rest
      obtain ⟨n,f,read,_,cells,inside⟩ := sat.owner h
      obtain ⟨_,_,small,value⟩ := sat.operand get
      change operand s width src = _ at value
      by_cases size : n+1 < 2^64
      · have good := replace_sound (x := .slot slot) (b := ⟨.buf width false,z⟩) sat
          (.buffer size (cells.push small)) (Interval.weaken (Interval.push_sound inside size) sub)
        exact .inl ⟨_,_,by simp [execute,act,Resize.eval,read,value,guard,size],
          post_write good⟩
      · exact .inr ⟨.unsupported,by simp [execute,act,Resize.eval,read,value,guard,size]; rfl⟩
    · contradiction
  | truncate slot len width =>
    obtain ⟨i,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨j,get,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · next sub =>
      cases rest
      obtain ⟨n,f,read,size,cells,inside⟩ := sat.owner h
      obtain ⟨_,live,_,value⟩ := sat.operand get
      change operand s 64 len = _ at value
      have le := Nat.min_le_left n (raw w.memory s (.reg len))
      have good := replace_sound (x := .slot slot) (b := ⟨.buf width false,z⟩) sat
        (.buffer (Nat.lt_of_le_of_lt le size) (cells.shrink le))
        (Interval.weaken (Interval.truncate_sound inside live.2) sub)
      exact .inl ⟨_,_,by simp [execute,act,Resize.eval,read,value],post_write good⟩
    · contradiction

end Oath.BIR.Generic.Safety
