import OathKernel.Boundaries
import OathKernel.Enumeration

namespace OathKernel

set_option backward.match.sparseCases false

/- Give the countable compilation explicit finite successor lists
   whenever its input transition relation is given by a Boolean test. -/
variable {X A : Type} {r : Board X A} {s : Board X Bool}

def TestsBoard (r : Board X A) :=
  ∃ g : X → A → X → Bool, ∀ x a y, r x a y ↔ g x a y = true

theorem TestsBoard.serialize [DecidableEq X] (h : TestsBoard r) (q : Listing A) :
    TestsBoard (OathKernel.serialize r q) := by
  obtain ⟨g,e⟩ := h
  refine ⟨fun ⟨x,i⟩ b y => if b then g x (q.atIndex i) y.1 && decide (y.2 = 0)
    else decide (y = (x,i+1)),?_⟩
  rintro ⟨x,i⟩ b y
  cases b
  · simp only [OathKernel.serialize,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  simp only [OathKernel.serialize,e,Bool.and_eq_true,decide_eq_true_eq,ite_true]

theorem TestsBoard.wrap [DecidableEq X] (h : TestsBoard s) :
    TestsBoard (wrapper s (fun _ => True)) := by
  obtain ⟨g,e⟩ := h
  let test : Entry X → Bool → Entry X → Bool := fun x b y => match x,y with
    | .start u,.play v => decide (v = u)
    | .start _,.guess _ | .start _,.count _ => true
    | .play u,.play v => g u b v
    | .guess a,.free => decide (b = a)
    | .free,.free => true
    | .count (i+1),.count j => decide (j = i)
    | _,_ => false
  refine ⟨test,?_⟩
  intro x b y
  cases x with
  | count i => cases i <;> cases y <;> simp [wrapper,test]
  | _ => cases y <;> simp [wrapper,test,e]

theorem TestsBoard.lists (h : TestsBoard s) (e : Listing X) :
    Listed (unboundedSchedule s e).raw := by
  obtain ⟨g,d⟩ := h
  let f := fun (z : X × Nat) (o : Option Bool) => match o with
    | none => [(z.1,z.2+1)]
    | some b =>
      let a := (booleans.times e).atIndex z.2
      if b = a.1 ∧ g z.1 b a.2 = true then [(a.2,0)] else []
  have mem (A : Prop) [Decidable A] (y z : X × Nat) :
      y ∈ (if A then [z] else []) ↔ A ∧ y = z := by
    by_cases t : A <;> simp [t]
  refine ⟨f,?_⟩
  rintro ⟨x,i⟩ (_|b) ⟨y,k⟩
  · exact ⟨fun h => ⟨True.intro,List.mem_singleton.mp h⟩,fun h => List.mem_singleton.mpr h.2⟩
  simp only [f,mem,Schedule.raw,unboundedSchedule,d,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t,r⟩,rfl,rfl⟩
    exact ⟨⟨Prod.ext t rfl,r⟩,rfl⟩
  rintro ⟨⟨t,r⟩,q⟩
  have w : y = ((booleans.times e).atIndex i).2 := congrArg Prod.snd t
  exact ⟨⟨congrArg Prod.fst t,w ▸ r⟩,w,q⟩

theorem enumerated_listed [DecidableEq X] (h : TestsBoard r) (e : Listing X) (q : Listing A) :
    Listed (enumeratedSystem r e q) := ((h.serialize q).wrap).lists _

theorem binary_listed_failure :
    ∃ (S : System (Location Unit) Bool Unit) (x : Location Unit),
      Listed S ∧ AllObservations S x ∧ ¬Answers S x := by
  let e : Listing Unit := ⟨fun _ => (),fun ⟨⟩ => ⟨0,rfl⟩⟩
  have h := binary_universal (fun _ _ _ => False) e e ()
  refine ⟨_,_,enumerated_listed ⟨fun _ _ _ => false,by simp⟩ e e,h.1,fun p => ?_⟩
  obtain ⟨_,f,_⟩ := win_step.mp (h.2.mp p) ()
  contradiction

end OathKernel
