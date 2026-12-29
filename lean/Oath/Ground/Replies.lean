import Oath.Ground.Total
import Oath.BIR.Generic.Wide

/- A menu lists possible continuations, even when there are infinitely
   many replies. A true mask bit rules out a child. Coverage and the
   correctness of every remaining child are independent obligations. -/
namespace Oath.Ground.Replies
open Oath.BIR.Generic
set_option backward.match.sparseCases false

variable {A C : Type}

def Covers (allow : A → Prop) (bad : C → A → Bool) (cs : List C) :=
  ∀ x, allow x → (∀ c ∈ cs, bad c x = true) → False

def Sound (allow : A → Prop) (bad : C → A → Bool) (cs : List C) (good : C → A → Prop) :=
  ∀ x, allow x → ∀ c ∈ cs, bad c x = false → good c x

structure Valid (allow : A → Prop) (bad : C → A → Bool) (cs : List C) (good : C → A → Prop) :
    Prop where
  covers : Covers allow bad cs
  sound : Sound allow bad cs good

def pick (bad : C → A → Bool) (x : A) (cs : List C)
    (hit : (∀ c ∈ cs, bad c x = true) → False) :
    {c // c ∈ cs ∧ bad c x = false} :=
  match cs with
  | [] => False.elim (hit fun _ h => nomatch h)
  | c::tail =>
    if h : bad c x = true then
      let r := pick bad x tail (fun miss => hit fun d m => by
        cases m with
        | head => exact h
        | tail _ t => exact miss d t)
      ⟨r.val,.tail _ r.property.1,r.property.2⟩
    else ⟨c,.head _,Bool.eq_false_iff.mpr h⟩

def Selector (allow : A → Prop) (cs : List C) (good : C → A → Prop) :=
  ∀ x, allow x → {c // c ∈ cs ∧ good c x}

variable {allow : A → Prop} {bad : C → A → Bool} {cs : List C} {good : C → A → Prop}

def direct {ok : Bool → A → Prop} (split : A → Bool)
    (left : ∀ x, allow x → split x = false → ok false x)
    (right : ∀ x, allow x → split x = true → ok true x) :
    Selector allow [false,true] ok := by
  intro x h
  cases e : split x with
  | false => exact ⟨false,.head _,left x h e⟩
  | true => exact ⟨true,.tail _ (.head _),right x h e⟩

def menu (checked : Valid allow bad cs good) : Selector allow cs good := fun x h =>
  let c := pick bad x cs (checked.covers x h)
  ⟨c.val,c.property.1,checked.sound x h _ c.property.1 c.property.2⟩

-- A single request and its continuation. The proposed masks have no
-- influence on either transition relation or the required postcondition.
def exec (allow : A → Prop) : Option A → Option A → Prop
  | none,some x => allow x
  | _,_ => False

def src (allow : A → Prop) (cs : List C) (good : C → A → Prop) :
    Option (C × A) → Option (C × A) → Prop
  | none,some (c,x) => allow x ∧ c ∈ cs ∧ good c x
  | _,_ => False

def matched (good : C → A → Prop) : Option A → Option (C × A) → Prop
  | none,none => True
  | some x,some (c,y) => x = y ∧ good c x
  | _,_ => False

def segment (select : Selector allow cs good) :
    Matcher (exec allow) (src allow cs good) (matched good) (fun _ _ => 0) := by
  intro x y i h e
  cases x <;> cases y <;> cases i <;> try exact False.elim e
  · rename_i r
    let c := select r e
    have move : src allow cs good none (some (c.val,r)) := ⟨e,c.property⟩
    exact ⟨some (c.val,r),.more .nil move,⟨rfl,c.property.2⟩,fun z => nomatch z⟩
  · exact False.elim h

theorem progressAt (select : Selector allow cs good) {x : Option A}
    (p : Path (exec allow) none 1 x) :
    ∃ n j, Path (src allow cs good) none (n+1) j ∧ matched good x j :=
  progress (Link.ofMatcher (rel := matched good) (rank := fun _ _ => 0)
    (a := exec allow) (b := src allow cs good) (segment select)) (t := none) (s := none) trivial p

def safe (allow : A → Prop) (bad : C → A → Bool) (cs : List C) (good : C → A → Prop) :
    Option A → Prop
  | none => True
  | some x => ∃ c, src allow cs good none (some (c,x)) ∧ bad c x = false

theorem allBranches (checked : Valid allow bad cs good) {x : A} (enabled : allow x) :
    Eventually (must (exec allow)) (fun y => safe allow bad cs good y ∧ y.isSome) none ∧
    ∀ n y, Path (fun i j => ¬i.isSome ∧ exec allow i j) none n y → safe allow bad cs good y := by
  apply block (safe allow bad cs good) (fun y => y.isSome) (fun y => y.isNone.toNat) _ none trivial
  intro i _
  cases i with
  | some _ => exact .inl rfl
  | none =>
    refine .inr ⟨⟨some x,enabled⟩,?_⟩
    intro y e
    cases y with
    | none => exact False.elim e
    | some r =>
      obtain ⟨c,m,v⟩ := pick _ r cs (checked.covers r e)
      exact ⟨⟨c,⟨e,m,checked.sound _ e c m v⟩,v⟩,Nat.zero_lt_one⟩

def response (s : State) (w : World) (bytes : List Nat) (r : Reply) : Config :=
  ((r.resolve w.memory).1.next s,⟨r.update w.memory,.interaction (point s) bytes r.events::w.history,w.mode⟩)

/-- Continue from the actual reply, including its scope changes and events.
    All replies, including waits and callbacks, must be covered. -/
theorem external {p : Code} {s : State} {i : Instruction} {bytes : List Nat} (w : World)
    (hit : fetch p (point s) = some i) (op : i.action = .effect bytes)
    {mask : C → Reply → Bool} {post : C → Config → Prop}
    (checked : Valid (fun _ => True) mask cs (fun c r => post c (response s w bytes r))) (r : Reply) :
    Wide p (.run s,w) (response s w bytes r) ∧ ∃ c ∈ cs, post c (response s w bytes r) := by
  let c := menu checked r trivial
  exact ⟨Wide.external hit op w r,c.val,c.property⟩

def allowed (f : FP) := Produced f f.nan
def signMask (f : FP) (c : Bool) (x : Nat) := !(c == f.negative x)
def correct (f : FP) (c : Bool) (x : Nat) := c = f.negative x
def labels := [false,true]

def splitSign (f : FP) : Selector (allowed f) labels (correct f) :=
  direct f.negative (fun _ _ h => h.symm) (fun _ _ h => h.symm)

theorem signs (f : FP) : Valid (allowed f) (signMask f) labels (correct f) := by
  constructor
  · intro x h miss
    obtain ⟨c,m,q⟩ := splitSign f x h
    specialize miss c m
    unfold signMask at miss
    unfold correct at q
    rw [q] at miss
    revert miss
    cases f.negative x <;> exact Bool.false_ne_true
  · intro x _ c _ e
    unfold signMask at e
    unfold correct
    revert e
    cases c <;> cases f.negative x <;> intro e <;> first | rfl | contradiction

theorem agree (f : FP) {x : Nat} (ok : allowed f x) :
    (splitSign f x ok).val = (menu (signs f) x ok).val :=
  Eq.trans (splitSign f x ok).property.2 (Eq.symm (menu (signs f) x ok).property.2)

def hole (c : Bool) (x : Nat) := if x = 0xffc00001 then true else signMask .f32 c x

theorem lost :
    allowed .f32 0xffc00001 ∧ ¬Covers (allowed .f32) hole labels ∧
    ∀ x, x ≠ 0xffc00001 → ∀ c, hole c x = signMask .f32 c x := by
  have real : allowed .f32 0xffc00001 := (Produced.alternative .f32).2
  refine ⟨real,fun h => h _ real (fun _ _ => rfl),?_⟩
  exact fun _ ne _ => ite_eq_right ne

-- Missing only one legal payload defeats coverage. Accepting both
-- children for every payload passes coverage but permits a false claim.
theorem controls :
    (Sound (allowed .f32) hole labels (correct .f32) ∧
      ¬Valid (allowed .f32) hole labels (correct .f32)) ∧
    (Covers (allowed .f32) (fun _ _ => false) labels ∧
      ¬Sound (allowed .f32) (fun _ _ => false) labels (correct .f32)) := by
  refine ⟨⟨?_,fun h => lost.2.1 h.covers⟩,fun _ _ h => Bool.false_ne_true (h false (.head _)),?_⟩
  · intro x hx c m e
    by_cases h : x = 0xffc00001
    · subst x; exact False.elim (Bool.false_ne_true e.symm)
    · exact (signs .f32).sound x hx c m ((lost.2.2 x h c).symm.trans e)
  · intro sound
    exact Bool.false_ne_true (sound _ lost.1 false (.head _) rfl)

theorem lostAtCut :
    ¬must (exec (allowed .f32)) none (safe (allowed .f32) hole labels (correct .f32)) := by
  intro h
  obtain ⟨c,_,e⟩ := h.2 (some 0xffc00001) lost.1
  exact Bool.false_ne_true e.symm

end Oath.Ground.Replies
