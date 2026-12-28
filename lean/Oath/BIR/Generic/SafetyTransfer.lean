import Oath.BIR.Generic.SafetyBinary

/- Local simulation of each admitted instruction. An unavailable operand
   is a refusal, since a request can change the entire continuation. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

structure Effect where
  write : Write
  range : Interval
  last : Option Comparison := none

def Effect.update (e : Effect) (a : Abstract) (z : Interval) :=
  {e.write.update a z with last := e.last}

def Effect.Valid (e : Effect) (mem : Memory) (s : State) (v : Nat) :=
  e.range.Mem v ∧ e.write.Exact mem s v ∧
    ∀ c, e.last = some c → c.Valid mem (e.write.apply s v)

theorem Effect.sound {e : Effect} (sat : Satisfies a s mem) (ok : e.Valid mem s v)
    (sub : e.range.within z) : Satisfies (e.update a z) (e.write.apply s v) mem := by
  have h := Write.sound sat ok.2.1 (Interval.weaken ok.1 sub)
  exact ⟨h.live,h.relations,h.copies,ok.2.2,h.storage⟩

def simple (d : Nat) (i : Interval) : Effect := ⟨{dst := .reg d},i,none⟩
def computed (d x : Nat) (e : Estimate) (c : Option Comparison := none) : Effect :=
  ⟨{dst := .reg d,origin := e.increment.map fun k => (.reg x,k)},e.range,c⟩

theorem simple_valid {i : Interval} (m : i.Mem v) : (simple d i).Valid mem s v :=
  ⟨m,(fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩

theorem computed_valid {e : Estimate} (m : e.Correct (raw mem s (.reg x)) v)
    (test : ∀ t, c = some t → t.Valid mem (write s d v)) : (computed d x e c).Valid mem s v := by
  refine ⟨m.1,?_,test⟩
  intro y k h
  change e.increment.map (fun k => (Loc.reg x,k)) = some (y,k) at h
  obtain ⟨n,inc,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact m.2 _ inc

def Abstract.operand (a : Abstract) (t : Integer) (r : Nat) : Cell :=
  (a.get (.reg r)).bind fun i =>
    if 0 < t.bits ∧ t.bits ≤ 64 ∧ i.hi < t.modulus then some i else none

theorem Satisfies.operand (sat : Satisfies a s mem) (ok : a.operand t r = some i) :
    0 < t.bits ∧ Live mem s (.reg r) i ∧ raw mem s (.reg r) < t.modulus ∧
    Generic.operand s t.bits r = some (raw mem s (.reg r)) := by
  obtain ⟨j,h,g⟩ := Option.bind_eq_some_iff.mp ok
  split at g
  · next valid =>
    cases g
    have x := sat.live _ _ h
    have lt := Nat.lt_of_le_of_lt x.2.2 valid.2.2
    exact ⟨valid.1,x,lt,operand_iff.mpr ⟨x.read,lt⟩⟩
  · contradiction

def Abstract.ordered (a : Abstract) (x y : Nat) :=
  a.establishes ⟨.reg y,.reg x,0⟩

theorem Satisfies.ordered (sat : Satisfies a s mem) (ok : a.ordered x y) :
    raw mem s (.reg y) ≤ raw mem s (.reg x) :=
  sat.established (d := ⟨.reg y,.reg x,0⟩) ok

def arithmetic (a : Abstract) (selected : Bool) (d : Nat) (t : Integer) (op : Arithmetic)
    (x y : Nat) (mode : Bounds) : Option Effect := do
  let i ← a.operand t x
  let j ← a.operand t y
  let pred := predict t op i j (a.ordered x y)
  if (mode = .checked ∨ mode = .proved) ∧ (selected = true → mode = .checked ∧ pred.isSome) then
    some (computed d x (pred.getD (unconstrained t)))
  else none

def assign (a : Abstract) : Action → Option Effect
  | .literal d v => some (simple d ⟨v,v⟩)
  | .baked d plan =>
    match plan.eval with
    | some (.word v) => some (simple d ⟨v,v⟩)
    | _ => none
  | .copy d x take => do
    let i ← a.get x
    return ⟨⟨d,if take then some x else none,some (x,0)⟩,i,none⟩
  | .cast d t u x => do
    let i ← a.operand t x
    return simple d (castRange t u i)
  | .complement d n x => do
    let _ ← a.operand ⟨n,false⟩ x
    return simple d (full ⟨n,false⟩)
  | .negWrap d t x => do
    let _ ← a.operand t x
    return simple d (full t)
  | .binary d t tag x y => do
    let i ← a.operand t x
    let j ← a.operand t y
    let e ← binary t i j (a.ordered x y) tag
    return computed d x e (comparison a d x y t i j tag)
  | _ => none

def evaluate (a : Abstract) (selected : Bool) : Action → Option Effect
  | .guard (.arithmetic d t op x y) b => arithmetic a selected d t op x y b
  | act => if selected then none else assign a act

def scalarTransfer (a : Abstract) (act : Action) (z : Interval) (selected : Bool) : Option Abstract := do
  let e ← evaluate a selected act
  let b := e.update a z
  if e.range.within z ∧ z.lo ≤ z.hi ∧ z.hi < 2^64 ∧ b.differences.length ≤ 1024 then
    some b
  else none

def Advances (p : Code) (w : World) (s : State) (ins : Instruction) (e : Effect) :=
  ∃ v, execute p w.mode s w.memory ins = .tick (.run (e.write.apply s v)) w.memory ∧ e.Valid w.memory s v

def Ends (p : Code) (w : World) (s : State) (ins : Instruction) :=
  ∃ reason, execute p w.mode s w.memory ins = finish s w.memory reason

def Discharged (selected : Bool) (act : Action) (s : State) (m : Memory) :=
  selected = true → ∃ c mode, act = .guard c mode ∧ Precondition c s m

variable {w : World}

theorem assign_sound {ins : Instruction} (sat : Satisfies a s w.memory)
    (ok : assign a ins.action = some e) (p : Code) : Advances p w s ins e := by
  unfold assign at ok
  split at ok
  · next d v h =>
    cases ok
    exact ⟨v,by simp only [execute,h]; rfl,simple_valid ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  · next d plan h =>
    split at ok
    · next v read =>
      cases ok
      exact ⟨v,by simp only [execute,h,read]; rfl,simple_valid ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    · contradiction
  · next d x take h =>
    obtain ⟨i,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have live := sat.live _ _ get
    refine ⟨raw w.memory s x,by simp only [execute,h,live.1]; rfl,live.2,?_,fun _ bad => nomatch bad⟩
    intro y k fromX
    cases fromX
    rfl
  · next d t u x h =>
    obtain ⟨i,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,live,lt,read⟩ := sat.operand get
    exact ⟨_,by simp only [execute,h,read]; rfl,simple_valid (cast_sound live.2 lt u)⟩
  · next d n x h =>
    obtain ⟨i,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,_,lt,read⟩ := sat.operand get
    refine ⟨2^n-1-raw w.memory s (.reg x),?_,simple_valid (full_mem (complement lt).1)⟩
    change operand s n x = _ at read
    simp only [execute,h,read]; rfl
  · next d t x h =>
    obtain ⟨i,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,_,_,read⟩ := sat.operand get
    exact ⟨t.encode (-t.value (raw w.memory s (.reg x))),by simp only [execute,h,read]; rfl,
      simple_valid (full_mem (t.encode_range _))⟩
  · next d t tag x y h =>
    obtain ⟨i,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨j,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨est,pred,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨width,lx,ltx,_⟩ := sat.operand hx
    obtain ⟨_,ly,lty,_⟩ := sat.operand hy
    obtain ⟨v,run,good⟩ := binary_sound width lx.2 ly.2 ltx lty sat.ordered pred
    refine ⟨v,?_,computed_valid good (fun _ test =>
      comparison_sound sat lx.2 ly.2 ltx lty run test)⟩
    simp [execute,h,lx.read,ly.read,run]
    rfl
  · contradiction

theorem arithmetic_sound {ins : Instruction} (sat : Satisfies a s w.memory)
    (act : ins.action = .guard (.arithmetic d t op x y) mode)
    (ok : arithmetic a selected d t op x y mode = some e) (p : Code) :
    Discharged selected ins.action s w.memory ∧ (Advances p w s ins e ∨ Ends p w s ins) := by
  obtain ⟨i,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨j,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · next allow =>
    cases rest
    obtain ⟨width,lx,ltx,_⟩ := sat.operand hx
    obtain ⟨_,ly,lty,_⟩ := sat.operand hy
    have success := fun {est} (pred : predict t op i j (a.ordered x y) = some est) =>
      predict_sound width lx.2 ly.2 ltx sat.ordered pred
    cases h : calculate t op (raw w.memory s (.reg x)) (raw w.memory s (.reg y)) with
    | error k =>
      have no : selected ≠ true := by
        intro sel
        obtain ⟨est,pred⟩ := Option.isSome_iff_exists.mp (allow.2 sel).2
        obtain ⟨_,eq,_⟩ := success pred
        rw [h] at eq; contradiction
      have fail := arithmetic_failure lx.read ly.read ltx lty h w.memory d ins.origin
      refine ⟨fun sel => False.elim (no sel),.inr ?_⟩
      rcases allow.1 with rfl|rfl
      · exact ⟨_,by simp only [execute,act]; exact fail.2.1⟩
      · exact ⟨_,by simp only [execute,act]; exact fail.2.2⟩
    | ok v =>
      have pass := arithmetic_success lx.read ly.read ltx lty h w.memory d ins.origin
      refine ⟨fun _ => ⟨_,_,act,pass.2.1⟩,.inl ⟨v,?_,?_⟩⟩
      · simp only [execute,act]
        rcases allow.1 with rfl|rfl
        · exact pass.2.2.2
        · exact pass.2.2.1.trans pass.2.2.2
      · apply computed_valid (c := none) _ (fun _ bad => nomatch bad)
        cases pred : predict t op i j (a.ordered x y) with
        | none => exact unconstrained_sound pass.1
        | some est =>
          obtain ⟨u,run,good⟩ := success pred
          rw [h] at run; cases run; exact good
  · contradiction

theorem evaluate_sound {ins : Instruction} (sat : Satisfies a s w.memory)
    (ok : evaluate a selected ins.action = some e) (p : Code) :
    Discharged selected ins.action s w.memory ∧ (Advances p w s ins e ∨ Ends p w s ins) := by
  unfold evaluate at ok
  split at ok
  · next _ _ _ _ _ _ h => exact arithmetic_sound sat h ok p
  · split at ok
    · contradiction
    · next no => exact ⟨fun yes => False.elim (no yes),.inl (assign_sound sat ok p)⟩

def nextSite (k : Site) : Site := {k with pc := k.pc+1}

theorem scalarTransfer_sound (sat : Satisfies a s w.memory) (hit : fetch p (point s) = some ins)
    (ok : scalarTransfer a ins.action z selected = some b) :
    Discharged selected ins.action s w.memory ∧
    ∀ t u, Step (dispatch p) (.run s,w) (.run t,u) →
      point t = nextSite (point s) ∧ t.saved = s.saved ∧ Satisfies b t u.memory := by
  obtain ⟨e,ev,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pass,how⟩ := evaluate_sound sat ev p
  refine ⟨pass,?_⟩
  intro t u step
  rcases how with ⟨v,run,valid⟩|⟨reason,run⟩
  · have eq := (tick_iff hit w run).mp step
    cases eq
    dsimp only at rest
    split at rest
    · next sub =>
      cases rest
      exact ⟨rfl,rfl,Effect.sound sat valid sub.1⟩
    · contradiction
  · have eq := (tick_iff hit w run).mp step
    cases eq

end Oath.BIR.Generic.Safety
