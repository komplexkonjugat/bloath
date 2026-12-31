import Oath.BIR.Generic.SafetyViews

/- A failed unselected bound ends execution. A selected bound needs a
   strict inequality, as well as a well-typed load or store at that index. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

def Container.check (k : Container) (slot ix r : Nat) (load : Bool) : Check :=
  match k,load with
  | .seq t,true => .load r slot ix t
  | .seq t,false => .store slot ix r t
  | .buf w u,true => .bufGet r slot ix w u
  | .buf w u,false => .bufSet slot ix r w u

-- IndexMax is an extra promise about the index, even for an in-bounds
-- access. Only array and slice operations admit that annotation.
def withinMax (k : Container) (index : Interval) : Bounds → Bool
  | .indexMax n => (k matches .seq _) && decide (index.hi ≤ n)
  | _ => true

def access (a : Abstract) (k : Container) (slot ix r : Nat) (load : Bool)
    (mode : Bounds) (z : Interval) (selected : Bool) : Option Abstract := do
  let length ← a.object slot k
  let index ← a.operand ⟨64,false⟩ ix
  if selected = true → withinMax k index mode ∧ a.inside slot ix length index then
    if load then
      if (full ⟨k.width,false⟩).within z then some (Write.update {dst := .reg r} a z) else none
    else
      let _ ← a.operand ⟨k.width,false⟩ r
      if k.writable ∧ length.within z then some a.stored else none
  else none

def Follows (p : Code) (w : World) (s : State) (ins : Instruction) (a : Abstract) :=
  (∃ t m, execute p w.mode s w.memory ins = .tick (.run t) m ∧ Post s a (t,m)) ∨ Ends p w s ins

variable {s : State} {m : Memory} {a b : Abstract} {i z : Interval} {k : Container}
  {w : World} {ins : Instruction} {slot ix r : Nat} {load selected : Bool} {mode : Bounds}

def AccessResult (s : State) (m : Memory) (c : Check) (a : Abstract) (ok : Prop) :=
  (ok → ∃ t, c.eval s m = some (.ok t) ∧ Post s a t) ∧
  (¬ok → c.eval s m = some (.error 3))

theorem load_sound (sat : Satisfies a s m) (get : a.objects (.slot slot) = some ⟨k,i⟩)
    (index : operand s 64 ix = some j) (sub : (full ⟨k.width,false⟩).within z) (r : Nat) :
    AccessResult s m (k.check slot ix r true) (Write.update {dst := .reg r} a z)
      (j < raw m s (.slot slot)) := by
  cases k with
  | seq shape =>
    obtain ⟨v,read,size,cells,_⟩ := sat.sequence get
    rw [← size]
    constructor
    · intro hit
      exact ⟨_,by simp [Container.check,Check.eval,readAt,read,index,hit,guard,cells j hit],
        load_result sat (cells j hit) sub r⟩
    · intro bad; simp [Container.check,Check.eval,readAt,read,index,bad]
  | buf width shared =>
    obtain ⟨v,read,size,cells,_⟩ := sat.buffer get
    rw [← size]
    constructor
    · intro hit
      obtain ⟨n,cell,small⟩ := cells j hit
      exact ⟨_,by simp [Container.check,Check.eval,read,index,hit,cell,guard,small],
        load_result sat small sub r⟩
    · intro bad; simp [Container.check,Check.eval,read,index,bad]

theorem store_sound (sat : Satisfies a s m) (get : a.objects (.slot slot) = some ⟨k,i⟩)
    (index : operand s 64 ix = some j) (src : operand s k.width r = some n) (ok : k.writable) :
    AccessResult s m (k.check slot ix r false) a.stored (j < raw m s (.slot slot)) := by
  have fits := (operand_iff.mp src).2
  cases k with
  | seq shape =>
    obtain ⟨v,read,size,_,writable⟩ := sat.sequence get
    obtain ⟨put,store,post⟩ := writable ok
    change operand s shape.width r = some n at src
    rw [← size]
    constructor
    · intro hit
      exact ⟨_,by simp [Container.check,Check.eval,read,store,index,src,hit],post j n hit fits⟩
    · intro bad; simp [Container.check,Check.eval,read,store,index,src,bad]
  | buf width shared =>
    obtain ⟨v,read,size,_,post⟩ := sat.buffer get
    change operand s width r = some n at src
    rw [← size]
    constructor
    · intro hit
      exact ⟨_,by simp [Container.check,Check.eval,read,index,src,hit],post j n hit fits⟩
    · intro bad; simp [Container.check,Check.eval,read,index,src,bad]

theorem access_step {hit : Prop} [Decidable hit] (act : ins.action = .guard c mode)
    (allowed : selected = true → hit)
    (result : AccessResult s w.memory c b hit) (p : Code) :
    Discharged selected ins.action s w.memory ∧ Follows p w s ins b := by
  constructor
  · intro yes
    obtain ⟨t,run,_⟩ := result.1 (allowed yes)
    exact ⟨c,mode,act,t,run⟩
  · have resolve (run : execute p w.mode s w.memory ins =
        checked.resolve s w.memory ins.origin c mode) : Follows p w s ins b := by
      by_cases h : hit
      · obtain ⟨⟨t,m⟩,eq,post⟩ := result.1 h
        exact .inl ⟨t,m,by simp only [run,checked.resolve,eq],post⟩
      · exact .inr ⟨if mode = .proved then .proofGap ins.origin else .trap 3 ins.origin,
          by simp only [run,checked.resolve,result.2 h]⟩
    cases mode with
    | checked | proved => exact resolve (by simp only [execute,act,checked])
    | indexMax max =>
      unfold Follows Ends
      simp only [execute,act,checked]
      split
      · exact .inr ⟨_,rfl⟩
      · next no =>
        split
        · exact .inr ⟨_,rfl⟩
        · next within =>
          have full := resolve (by simp only [execute,act,checked,ite_eq_right no,ite_eq_right within])
          simpa only [Follows,Ends,execute,act,checked,ite_eq_right no,ite_eq_right within] using full

theorem access_sound (sat : Satisfies a s w.memory)
    (act : ins.action = .guard (k.check slot ix r load) mode)
    (ok : access a k slot ix r load mode z selected = some b) (p : Code) :
    Discharged selected ins.action s w.memory ∧ Follows p w s ins b := by
  obtain ⟨length,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨index,get,rest⟩ := Option.bind_eq_some_iff.mp rest
  have live := object_hit read
  have ixRead := (sat.operand get).2.2.2
  split at rest
  · next allowed =>
    apply access_step act (hit := raw w.memory s (.reg ix) < raw w.memory s (.slot slot))
      (fun yes => sat.inside live (operand_hit get) (allowed yes).2) _ p
    cases load with
    | true =>
      simp only [ite_true] at rest
      split at rest
      · next sub => cases rest; exact load_sound sat live ixRead sub r
      · contradiction
    | false =>
      simp only [Bool.false_eq_true,ite_false] at rest
      obtain ⟨_,src,rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest
      · next h => cases rest; exact store_sound sat live ixRead (sat.operand src).2.2.2 h.1
      · contradiction
  · contradiction

end Oath.BIR.Generic.Safety
