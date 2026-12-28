import Oath.BIR.Generic.SafetyFacts

/- A bitcast and a move transport the original word, even if a previous
   operation could have written several different NaNs. Arithmetic uses
   the full output type unless the input facts force a quiet NaN. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

def quietRange (f : FP) : Interval := ⟨f.nan,2^f.width-1⟩

theorem quiet_mem (h : Produced f f.nan v) : (quietRange f).Mem v :=
  ⟨h.bounds.1,Nat.le_sub_one_of_lt h.bounds.2⟩

theorem quiet_divisor (f : FP) (numerator : Interval) :
    divSafe ⟨f.width,false⟩ numerator (quietRange f) :=
  decide_eq_true ⟨by cases f <;> decide,.inl rfl⟩

def isNaN (f : FP) (i : Interval) :=
  decide (i.lo = i.hi ∧ f.infinity < f.mag i.lo)

theorem isNaN_sound {i : Interval} (live : i.Mem x) (ok : isNaN f i) :
    f.infinity < f.mag x := by
  obtain ⟨eq,lt⟩ := of_decide_eq_true ok
  rw [Nat.le_antisymm (Nat.le_trans live.2 (Nat.le_of_eq eq.symm)) live.1]
  exact lt

theorem nan_binary (f : FP) (lt : tag < 21)
    (bad : f.infinity < f.mag x ∨ f.infinity < f.mag y) :
    f.binary tag x y = f.nan := by
  unfold FP.binary
  simp only [ite_eq_right (Nat.not_le.mpr lt),ite_eq_left bad]

-- Each member of this transfer is checked for availability and width.
-- The original opcode supplies signedness and the result format.
def floatEffect (a : Abstract) (d : Loc) : FP.Op → Option Effect
  | .move f src take => do
    let i ← a.get src
    guard (i.hi < 2^f.width)
    return ⟨⟨d,if take then some src else none,some (src,0)⟩,i,none⟩
  | .bitcast f x => do
    let i ← a.operand ⟨f.width,false⟩ x
    return ⟨⟨d,none,some (.reg x,0)⟩,i,none⟩
  | .neg f x => do
    let _ ← a.operand ⟨f.width,false⟩ x
    return ⟨{dst := d},full ⟨f.width,false⟩,none⟩
  | .binary f tag x y => do
    let i ← a.operand ⟨f.width,false⟩ x
    let j ← a.operand ⟨f.width,false⟩ y
    guard (FP.binaryTag tag)
    let q := tag < 21 ∧ (isNaN f i || isNaN f j) = true
    return ⟨{dst := d},if q then quietRange f else full ⟨if 21 ≤ tag then 1 else f.width,false⟩,none⟩
  | .math f tag x => do
    let i ← a.operand ⟨f.width,false⟩ x
    guard (tag < 5)
    return ⟨{dst := d},if tag ≠ 1 ∧ isNaN f i then quietRange f else full ⟨f.width,false⟩,none⟩
  | .fromInt f t x => do
    let _ ← a.operand t x
    return ⟨{dst := d},full ⟨f.width,false⟩,none⟩
  | .toInt f t x => do
    let _ ← a.operand ⟨f.width,false⟩ x
    return ⟨{dst := d},full t,none⟩
  | .convert f g x => do
    let i ← a.operand ⟨f.width,false⟩ x
    guard (f ≠ g)
    return ⟨{dst := d},if isNaN f i then quietRange g else full ⟨g.width,false⟩,none⟩

theorem passed {p : Prop} [Decidable p] (h : (guard p : Option Unit) = some x) : p := by
  unfold guard at h; split at h
  · assumption
  · contradiction

variable {s : State} {m : Memory} {op : FP.Op} {a : Abstract} {e : Effect} {d : Loc}

theorem floatEffect_sound (sat : Satisfies a s m) (ok : floatEffect a d op = some e) :
    ∃ v, op.eval s = some v ∧ ∀ u, op.Choice v u →
      e.write.apply s u = s.write d (.word u) op.kill ∧ e.Valid m s u := by
  have generic {o : FP.Op} {v u : Nat} (run : o.eval s = some v) (choice : o.Choice v u) :
      (full ⟨o.width,false⟩).Mem u := full_mem (FP.Op.choice_width run choice)
  cases op with
  | move f src take =>
    obtain ⟨i,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,limit,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have live := sat.live _ _ get
    have lt := Nat.lt_of_le_of_lt live.2.2 (passed limit)
    refine ⟨_,(FP.move_iff s f src take).mpr ⟨live.1,lt⟩,?_⟩
    intro u choice
    change raw m s src = u at choice
    subst u
    exact ⟨by cases take <;> rfl,live.2,fun _ _ h => by cases h; rfl,fun _ bad => nomatch bad⟩
  | bitcast f x =>
    obtain ⟨i,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,live,_,read⟩ := sat.operand get
    refine ⟨_,read,?_⟩
    intro u choice
    change raw m s (.reg x) = u at choice
    subst u
    exact ⟨rfl,live.2,fun _ _ h => by cases h; rfl,fun _ bad => nomatch bad⟩
  | neg f x =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have read : operand s f.width x = some _ := (sat.operand get).2.2.2
    have run : (FP.Op.neg f x).eval s = some (f.negate (raw m s (.reg x))) := by
      rw [FP.Op.eval,read]; rfl
    exact ⟨_,run,fun _ c => ⟨rfl,generic run c,(fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩⟩
  | fromInt f t x =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have read := (sat.operand get).2.2.2
    have run : (FP.Op.fromInt f t x).eval s = some (f.fromInt (t.value (raw m s (.reg x)))) := by
      rw [FP.Op.eval,read]; rfl
    exact ⟨_,run,fun _ c => ⟨rfl,generic run c,(fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩⟩
  | toInt f t x =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have read : operand s f.width x = some _ := (sat.operand get).2.2.2
    have run : (FP.Op.toInt f t x).eval s = some (f.toInt t.bits t.signed (raw m s (.reg x))) := by
      rw [FP.Op.eval,read]; rfl
    exact ⟨_,run,fun _ c => ⟨rfl,full_mem (FP.Op.choice_width run c),
      (fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩⟩
  | binary f tag x y =>
    obtain ⟨i,left,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨j,right,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,valid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have l : operand s f.width x = some _ := (sat.operand left).2.2.2
    have r : operand s f.width y = some _ := (sat.operand right).2.2.2
    have run : (FP.Op.binary f tag x y).eval s =
        some (f.binary tag (raw m s (.reg x)) (raw m s (.reg y))) := by
      simp [FP.Op.eval,guard,passed valid,l,r]
    refine ⟨_,run,fun u c => ⟨rfl,?_,(fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩⟩
    dsimp only
    split
    · next q =>
      have bad := (Bool.or_eq_true_iff.mp q.2).imp (isNaN_sound (sat.operand left).2.1.2)
        (isNaN_sound (sat.operand right).2.1.2)
      rw [nan_binary f q.1 bad] at c
      have range : 16 ≤ tag ∧ tag ≤ 19 :=
        (of_decide_eq_true (passed valid)).resolve_right fun h => Nat.not_le.mpr q.1 h.1
      have arith : (FP.Op.binary f tag x y).arithmetic = some f := ite_eq_left range
      rw [FP.Op.Choice,arith] at c
      exact quiet_mem c
    · exact generic run c
  | math f tag x =>
    obtain ⟨i,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,valid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have read : operand s f.width x = some _ := (sat.operand get).2.2.2
    have run : (FP.Op.math f tag x).eval s = some (f.math tag (raw m s (.reg x))) := by
      simp [FP.Op.eval,guard,passed valid,read]
    refine ⟨_,run,fun u c => ⟨rfl,?_,(fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩⟩
    dsimp only
    split
    · next q =>
      have bad := isNaN_sound (sat.operand get).2.1.2 q.2
      rw [FP.math,ite_eq_right q.1,ite_eq_left bad] at c
      have arith : (FP.Op.math f tag x).arithmetic = some f := ite_eq_left q.1
      rw [FP.Op.Choice,arith] at c
      exact quiet_mem c
    · exact generic run c
  | convert f g x =>
    obtain ⟨i,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,valid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have read : operand s f.width x = some _ := (sat.operand get).2.2.2
    have run : (FP.Op.convert f g x).eval s = some (f.convert g (raw m s (.reg x))) := by
      simp [FP.Op.eval,guard,passed valid,read]
    refine ⟨_,run,fun u c => ⟨rfl,?_,(fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩⟩
    dsimp only
    split
    · next q =>
      rw [FP.convert,ite_eq_left (isNaN_sound (sat.operand get).2.1.2 q)] at c
      exact quiet_mem c
    · exact generic run c

def floatStep (a : Facts) (d : Loc) (op : FP.Op) (z : Interval) : Option Facts := do
  let e ← floatEffect a.base d op
  guard (e.range.within z)
  return a.install e.write (e.update a.base z) none

theorem floatStep_sound {a : Facts} {w : World} (sat : Holds a s w.memory)
    (hit : fetch p (point s) = some i) (act : i.action = .fp d op)
    (ok : floatStep a d op z = some b) : Next p s w b := by
  obtain ⟨e,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,sub,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨v,run,good⟩ := floatEffect_sound sat.sat get
  intro t u step
  obtain ⟨r,choice,eq⟩ := (Wide.float_iff hit act run w).mp step
  cases eq
  obtain ⟨same,out⟩ := good r choice
  exact ⟨rfl,rfl,same ▸ sat.effect out (passed sub)⟩

end Oath.BIR.Generic.Safety
