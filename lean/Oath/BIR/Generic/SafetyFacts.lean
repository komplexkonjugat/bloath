import Oath.BIR.Generic.SafetyMemory
import Oath.BIR.Generic.Wide
import Oath.BIR.Generic.Aggregates

/- Non-word facts are reconstructed from the linked instructions. In
   particular no annotation may identify the active arm, claim that a
   lane is NaN, or introduce a copy of a value. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

def HasNaN (f : FP) (xs : List Nat) := ∃ x ∈ xs, f.infinity < f.mag x

inductive Info where
  | fields (form : Form) (values : List Interval)
  | sum (decl : Nat) (arms : List (List Interval))
  | array (width : Nat) (values : List Interval)
  | lanes (ty : Simd) (nan : Bool)
  | mask (count : Nat)
  deriving DecidableEq

def Info.Holds (v : Datum) : Info → Prop
  | .fields f is => ∃ xs, v = f.pack (xs.map Datum.word) ∧ Paired Interval.Mem is xs
  | .sum decl arms => ∃ k is xs, Wire.itemAt arms k = some is ∧
      v = .variant decl k (xs.map Datum.word) ∧ Paired Interval.Mem is xs
  | .array w is => ∃ xs, v = .owned w xs.length (sliceWord xs) ∧
      Paired Interval.Mem is xs ∧ ∀ x ∈ xs, x < 2^w
  | .lanes ty nan => ∃ xs, v = .lanes ty.format xs ∧ Simd.Words ty.format.width ty.count xs ∧
      (nan = true → HasNaN ty.format xs)
  | .mask n => ∃ xs, v = Simd.mask xs ∧ Simd.Words 1 n xs

inductive Witness where
  | copy (reg : Nat) (src : Loc)
  | tag (reg : Nat) (src : Loc) (decl value : Nat)

def Witness.Valid (s : State) : Witness → Prop
  | .copy r x => s.frame.get (.reg r) = s.frame.get x
  | .tag r x decl value => ∃ k fields, word s r = some k ∧
      s.frame.get x = some (.variant decl k fields) ∧ s.frame.get (.reg value) = s.frame.get x

structure Facts where
  base : Abstract
  data : Loc → Option Info := fun _ => none
  last : Option Witness := none

structure Holds (a : Facts) (s : State) (m : Memory) : Prop where
  sat : Satisfies a.base s m
  values : ∀ x i, a.data x = some i → ∃ v, s.frame.get x = some v ∧ i.Holds v
  witness : ∀ k, a.last = some k → k.Valid s

def Facts.plain (a : Abstract) : Facts := {base := a}

theorem Satisfies.plain (sat : Satisfies a s m) : Holds (.plain a) s m :=
  ⟨sat,(fun _ _ bad => nomatch bad),fun _ bad => nomatch bad⟩

def Facts.install (a : Facts) (w : Write) (base : Abstract) (info : Option Info)
    (last : Option Witness := none) : Facts :=
  ⟨base,fun x => if x = w.dst then info else if some x = w.kill then none else a.data x,last⟩

def Facts.put (a : Facts) (w : Write) (i : Info) (last : Option Witness := none) :=
  a.install w (w.install a.base none none) (some i) last

def Facts.setWord (a : Facts) (w : Write) (z : Interval) (last : Option Witness := none) :=
  a.install w (w.update a.base z) none last

variable {a : Facts} {w : Write} {s : State} {m : Memory} {z : Interval}

theorem Holds.install (h : Holds a s m) (sat : Satisfies base (w.set s v) m)
    (val : ∀ i, info = some i → Info.Holds v i)
    (test : ∀ k, last = some k → Witness.Valid (w.set s v) k) :
    Holds (a.install w base info last) (w.set s v) m := by
  refine ⟨sat,?_,test⟩
  intro x i hit
  simp only [Facts.install] at hit
  split at hit
  · next eq =>
    subst x
    exact ⟨_,by simp [Write.set,Stack.write,Frame.write],val i hit⟩
  · next ne =>
    split at hit
    · contradiction
    · next nk =>
      rw [Write.framed (w := w) ⟨ne,nk⟩]
      exact h.values _ _ hit

theorem Holds.put (h : Holds a s m) (val : Info.Holds v i) (fresh : w.origin = none)
    (test : ∀ k, last = some k → Witness.Valid (w.set s v) k) :
    Holds (a.put w i last) (w.set s v) m := by
  apply h.install _ (fun _ eq => by cases eq; exact val) test
  exact Write.install_sound h.sat (fun _ _ eq => nomatch fresh.symm.trans eq)
    (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

theorem Holds.setWord (h : Holds a s m) (out : z.Mem v) (eq : w.Exact m s v)
    (test : ∀ k, last = some k → Witness.Valid (w.apply s v) k) :
    Holds (a.setWord w z last) (w.apply s v) m :=
  h.install (Write.sound h.sat eq out) (fun _ bad => nomatch bad) test

theorem Holds.effect {e : Effect} (h : Holds a s m) (vld : e.Valid m s v)
    (sub : e.range.within z) :
    Holds (a.install e.write (e.update a.base z) none) (e.write.apply s v) m :=
  h.install (Effect.sound h.sat vld sub) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

def Facts.readWords (a : Facts) (rs : List Nat) := rs.mapM fun r => a.base.get (.reg r)

theorem Holds.readWords (h : Holds a s m) (read : a.readWords rs = some is) :
    ∃ xs, gather s rs = some (xs.map Datum.word) ∧ Paired Interval.Mem is xs := by
  unfold Facts.readWords at read
  unfold gather
  induction rs generalizing is with
  | nil => cases read; exact ⟨[],rfl,.nil⟩
  | cons r rs ih =>
    rw [List.mapM_cons] at read ⊢
    obtain ⟨i,get,js,rest,rfl⟩ := (show ∃ i, a.base.get (.reg r) = some i ∧
      ∃ js, rs.mapM (fun x => a.base.get (.reg x)) = some js ∧ i::js = is from by
        simpa [Option.bind_eq_some_iff] using read)
    obtain ⟨xs,more,vals⟩ := ih rest
    have live := h.sat.live _ _ get
    exact ⟨_::xs,by simp [live.1,more],.cons live.2 vals⟩

theorem paired_item (pairs : Paired Interval.Mem is xs) (get : Wire.itemAt is i = some z) :
    ∃ x, Wire.itemAt (xs.map Datum.word) i = some (.word x) ∧ z.Mem x := by
  induction pairs generalizing i with
  | nil => cases i <;> contradiction
  | cons rel _ ih =>
    cases i with
    | zero => cases get; exact ⟨_,rfl,rel⟩
    | succ i => exact ih get

theorem paired_set (pairs : Paired Interval.Mem is xs) (new : z.Mem v) (i : Nat) :
    Paired Interval.Mem (is.set i z) (xs.set i v) ∧
    (xs.set i v).map Datum.word = (xs.map Datum.word).set i (.word v) := by
  induction pairs generalizing i with
  | nil => cases i <;> exact ⟨.nil,rfl⟩
  | cons rel tail ih =>
    cases i with
    | zero => exact ⟨.cons new tail,rfl⟩
    | succ i => exact ⟨.cons rel (ih i).1,congrArg (List.cons _) (ih i).2⟩

def Next (p : Code) (s : State) (w : World) (b : Facts) :=
  ∀ t u, Wide p (.run s,w) (.run t,u) →
    point t = nextSite (point s) ∧ t.saved = s.saved ∧ Holds b t u.memory

theorem written {world : World} (hit : fetch p (point s) = some i)
    (ordinary : i.action.floating = false)
    (run : execute p world.mode s world.memory i = .tick (.run (w.set s v)) world.memory)
    (h : Holds b (w.set s v) world.memory) : Next p s world b := by
  intro t u step
  cases (tick_iff hit world run).mp (Wide.ordinary hit ordinary step)
  exact ⟨rfl,rfl,h⟩

end Oath.BIR.Generic.Safety
