import OathKernel.CompositionClass

/- A complete service for a positive depth. Its second projection answers
   one existential predicate query whose body has the next smaller depth.
   The code of the body is data. The internal equations make this service
   available at that very depth, without a separate truth primitive. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def jump (i : Nat) (p : Predicate) :=
  packPred p (fun y => lowerAt (i+1) p y.left y.right)

def over (B : Operator) := fun p => baseScope (B p)

variable {i : Nat} {F G B : Operator}

theorem over_iff (i : Nat) (B F : Operator) :
    Slice false i (over B) F ↔ ∃ G, Describes i G ∧ F = G ∘ B := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨fun p => truth i p c, ⟨c,fun _ _ => .rfl⟩,op_ext (fun p x => ?_)⟩
    change F p x ↔ truth i (B p) c x
    rw [← no_return]
    exact (h p x).symm
  · rintro ⟨G,h,rfl⟩
    exact h.slice (Nat.le_refl _) (over B) false

theorem lower_query (i : Nat) (p : Predicate) (c x : Tree) :
    lowerTest false i p zeroPred c x ↔ lowerAt (i+1) p c x := by
  constructor
  · rintro ⟨q,t,e,u,h⟩
    refine ⟨q,e,?_⟩
    rw [← no_return]
    exact (projected_query false i q c x).mp ⟨t,u,h⟩
  · rintro ⟨q,e,h⟩
    rw [← no_return] at h
    obtain ⟨t,u,v⟩ := (projected_query false i q c x).mpr h
    exact ⟨q,t,e,u,v⟩

theorem jump_depth (i : Nat) : Describes (i+1) (jump i) := by
  have cur : Readable baseScope (fun z => z) := .current
  have lower := represent_lower false i i (b := false)
    (fun f g v => represent_equations false i i (Nat.le_refl _) f g v) cur .zero
  exact Describes.read.pack ((base_slice ..).mp (lower.congr (fun _ _ => lower_query ..)))

theorem through_jump (p : Describes (i+1) F) : Slice false 0 (over (jump i)) F := by
  obtain ⟨c,e⟩ := p
  apply Slice.congr (F := fun z => truth (i+1) z c) _ e
  clear e
  have cur : Slice false 0 (over (jump i)) (fun z => z) :=
    Slice.read.pull (Routed.nil.pair .input)
  induction c using classify.induct with
  | case1 => simpa only [truth_eq,classify] using
      (Slice.bot (s := over (jump i)) (b := false) (k := 0))
  | case2 op =>
    have tag (a : Nat) : Slice false 0 (over (jump i)) (fun _ _ => op = key a) :=
      .eq (.constant op) (.constant _)
    apply (((tag 0).and (.eq Routed.input.left Routed.input.right)).or
      ((tag 1).and cur)).congr
    intro z x; rw [truth_eq]; rfl
  | case3 op a d ih₁ ih₂ =>
    have tag (k : Nat) : Slice false 0 (over (jump i)) (fun _ _ => op = key k) :=
      .eq (.constant op) (.constant _)
    have step : Slice false 0 (over (jump i)) (fun z => lowerAt (i+1) z a) :=
      Slice.read.pull ((Routed.constant (key 1)).pair ((Routed.constant a).pair .input))
    have out := ((tag 0).and (ih₁.and ih₂)).or (((tag 1).and (ih₁.or ih₂)).or
      (((tag 2).and (ih₁.imp ih₂)).or (((tag 3).and ih₁.all).or (((tag 4).and ih₁.ex).or
        (((tag 5).and (ih₂.pull ⟨a,fun _ => rfl⟩)).or ((tag 6).and step))))))
    apply out.congr
    intro z u; simp only [truth_eq]; rfl

theorem jump_complete (i : Nat) (F : Operator) :
    Describes (i+1) F ↔ ∃ G, Describes 0 G ∧ F = G ∘ jump i := by
  constructor
  · exact fun h => (over_iff ..).mp (through_jump h)
  rintro ⟨G,h,rfl⟩
  exact h.post (jump_depth i)

/- Words are written in function composition order, the service at the
   right end is called first. Entry i stands for depth i+1. -/
def tower : List Nat → Operator
  | [] => id
  | i::w => jump i ∘ tower w

def Level (w : List Nat) (F : Operator) := Slice false 0 (over (tower w)) F

variable {u v w : List Nat}

theorem Level.factor (w : List Nat) (F : Operator) :
    Level w F ↔ ∃ G, Describes 0 G ∧ F = G ∘ tower w := over_iff ..

theorem Level.zero : Level [] F ↔ Describes 0 F := base_slice ..

theorem Level.tower (w : List Nat) : Level w (OathKernel.tower w) := Slice.read

theorem Level.step (i : Nat) (w : List Nat) (F : Operator) :
    Level (i::w) F ↔ ∃ G, Describes (i+1) G ∧ F = G ∘ OathKernel.tower w := by
  rw [factor]
  constructor
  · rintro ⟨G,h,rfl⟩
    exact ⟨_,h.post (jump_depth i),rfl⟩
  rintro ⟨G,h,rfl⟩
  obtain ⟨A,a,rfl⟩ := (jump_complete ..).mp h
  exact ⟨_,a,rfl⟩

theorem single_level (i : Nat) (F : Operator) : Level [i] F ↔ Describes (i+1) F := by
  rw [Level.step]
  exact ⟨fun ⟨_,h,e⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem Level.pre (h : Level w F) (e : Describes 0 G) : Level w (F ∘ G) := by
  induction w generalizing F with
  | nil => exact zero.mpr ((zero.mp h).pre e)
  | cons i w ih =>
    obtain ⟨f,g,rfl⟩ := (step ..).mp h
    obtain ⟨a,b,t⟩ := (factor ..).mp (ih (Level.tower w))
    refine (step ..).mpr ⟨_,g.pre b,?_⟩
    exact congrArg (fun z : Operator => f ∘ z) t

theorem tower_append (u v : List Nat) : tower (u++v) = tower u ∘ tower v := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append,tower,ih]; rfl

theorem Level.compose (f : Level u F) (g : Level v G) : Level (u++v) (F ∘ G) := by
  obtain ⟨a,b,rfl⟩ := (factor ..).mp g
  obtain ⟨m,n,e⟩ := (factor ..).mp (f.pre b)
  refine (factor ..).mpr ⟨_,n,?_⟩
  rw [tower_append]
  exact congrArg (fun z : Operator => z ∘ OathKernel.tower v) e

theorem factor_word (u v : List Nat) (F : Operator) :
    Level (u++v) F ↔ ∃ G H, Level u G ∧ Level v H ∧ F = G ∘ H := by
  constructor
  · intro h
    obtain ⟨g,f,rfl⟩ := (Level.factor ..).mp h
    rw [tower_append]
    exact ⟨_,_,(Level.factor ..).mpr ⟨_,f,rfl⟩,Level.tower v,rfl⟩
  rintro ⟨_,_,u,v,rfl⟩
  exact u.compose v

theorem factor_stage (i : Nat) (w : List Nat) (F : Operator) :
    Level (i::w) F ↔ ∃ G H, Describes (i+1) G ∧ Level w H ∧ F = G ∘ H := by
  change Level ([i]++w) F ↔ _
  simp only [factor_word [i] w, single_level]

end OathKernel
