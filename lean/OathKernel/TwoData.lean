import OathKernel.Blocks

/- Two names for data suffice. The second can be shadowed inside a
   nested route traversal because a walk step needs only its argument. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def Val (r : Nat) (f : Env → Tree) := Emits r (DataAt f)
def reg (i : Bool) (ρ : Env) := ρ.1 i.toNat

variable {r : Nat} {f g h : Env → Tree}

theorem reg_self (i : Bool) (ρ : Env) (x : Tree) : reg i (set ρ i.toNat x) = x := by
  simp [reg, set, updateVar]

theorem reg_other (i : Bool) (ρ : Env) (x : Tree) : reg i (set ρ (!i).toNat x) = reg i ρ := by
  cases i <;> rfl

theorem Val.nil : Val r (fun _ => .nil) := by
  apply Emits.none {op := 0}
  · intro t
    exact ⟨.inl (by decide), rfl, by simp [Few], fun _ => by simp [Row.small]⟩
  intro t w i a
  have e : hd w i = .nil := a.1
  exact ⟨by rw [value,e], by intro n; cases n <;> simp [depthAt,e,depthStep],
    fun m _ => by rw [m.atHead e]; rfl⟩

theorem Val.reg (i : Bool) : Val r (OathKernel.reg i) := by
  apply Emits.none {op := 1, a := i.toNat}
  · intro t
    refine ⟨.inl (of_decide_eq_true rfl), ?_, by simp [Few, i.toNat_lt], fun _ => ?_⟩
    · exact decide_eq_true (Nat.lt_trans i.toNat_lt (by decide : 2 < 64))
    simp [Row.small, Nat.lt_trans i.toNat_lt (by decide : 2 < 65536)]
  intro t w j a
  have e : hd w j = .var i.toNat := a.1
  exact ⟨by rw [value,e], by intro n; cases n <;> simp [depthAt,e,depthStep],
    fun m _ => by rw [m.atHead e]; rfl⟩

theorem Val.pair (p : Val r f) (q : Val r g) : Val r (fun ρ => .fork (f ρ) (g ρ)) := by
  apply Emits.two p q (fun i j => {op := 2, a := i, b := j})
  · intro t i j u v
    exact ⟨.inl (of_decide_eq_true rfl), Bool.and_eq_true_iff.mpr ⟨u.typed,v.typed⟩,
      by simp [Few],fun h => by simp [Row.small, u.word h, v.word h]⟩
  intro t w i j k _ _ u v a
  have e : hd w k = .fork i j := a.1
  exact ⟨by rw [value,e],
    by intro n; cases n <;> simp only [depthAt,e,depthStep,u.depth,v.depth,Nat.max_self],
    fun m _ => by simp only [m.atHead e,meaning,u.reads m,v.reads m]⟩

theorem Val.left (p : Val r f) : Val r (fun ρ => (f ρ).left) := by
  apply Emits.one p (fun i => {op := 3, a := i})
  · intro t i u
    exact ⟨.inl (of_decide_eq_true rfl),u.typed,by simp [Few],fun h => by simp [Row.small, u.word h]⟩
  intro t w i j _ u a
  have e : hd w j = .left i := a.1
  exact ⟨by rw [value,e], by intro n; cases n <;> simp [depthAt,e,depthStep,u.depth],
    fun m _ => by simp only [m.atHead e,meaning,u.reads m]⟩

theorem Val.right (p : Val r f) : Val r (fun ρ => (f ρ).right) := by
  apply Emits.one p (fun i => {op := 4, a := i})
  · intro t i u
    exact ⟨.inl (of_decide_eq_true rfl),u.typed,by simp [Few],fun h => by simp [Row.small, u.word h]⟩
  intro t w i j _ u a
  have e : hd w j = .right i := a.1
  exact ⟨by rw [value,e], by intro n; cases n <;> simp [depthAt,e,depthStep,u.depth],
    fun m _ => by simp only [m.atHead e,meaning,u.reads m]⟩

theorem Val.select (p : Val r f) (q : Val r g) (d : Val r h) :
    Val r (fun ρ => (f ρ).select (g ρ) (h ρ)) := by
  apply Emits.three p q d (fun i j k => {op := 5, a := i, b := j, c := k})
  · intro t i j k u v l
    exact ⟨.inl (of_decide_eq_true rfl), Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨u.typed,v.typed⟩,l.typed⟩,
      by simp [Few], fun h => by simp [Row.small, u.word h, v.word h,l.word h]⟩
  intro t w i j k z u v l a
  have e : hd w z = .sel i j k := a.1
  exact ⟨by rw [value,e],
    by intro n; cases n <;> simp only [depthAt,e,depthStep,u.depth,v.depth,l.depth,Nat.max_self],
    fun m _ => by simp only [m.atHead e,meaning,u.reads m,v.reads m,l.reads m]⟩

theorem Val.fold {s : Env → Tree → Tree} (p : Val r f) (q : Val r g) (d : Val r h)
    (v : Bool) (step : ∀ ρ z, h (set ρ v.toNat z) = s ρ z) :
    Val r (fun ρ => Tree.fold (g ρ) (s ρ) (f ρ)) := by
  apply Emits.three p q d (fun i j k => {op := 6, a := i, b := j, c := k, d := v.toNat})
  · intro t i j k u y l
    exact ⟨.inl (of_decide_eq_true rfl), Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨u.typed,y.typed⟩,l.typed⟩,
        decide_eq_true (Nat.lt_trans v.toNat_lt (by decide : 2 < 64))⟩,
      by simp [Few,v.toNat_lt], fun h => by simp [Row.small, u.word h, y.word h,l.word h,
        Nat.lt_trans v.toNat_lt (by decide : 2 < 65536)]⟩
  intro t w i j k z u y l a
  have e : hd w z = .fold i j k v.toNat := a.1
  exact ⟨by rw [value,e],
    by intro n; cases n <;> simp only [depthAt,e,depthStep,u.depth,y.depth,l.depth,Nat.max_self],
    fun m _ => by simp only [m.atHead e,meaning,u.reads m,y.reads m,l.reads m,step]⟩

theorem Val.constant (a : Tree) : Val r (fun _ => a) := by
  induction a with
  | nil => exact .nil
  | fork _ _ u v => exact u.pair v

theorem Val.walk (p : Val r f) (q : Val r g) :
    Val r (fun ρ => OathKernel.walk (f ρ) (g ρ)) := by
  have u := Val.reg (r := r) false
  have d := u.left.left
  have t := u.right.right
  have w : Val r (fun ρ => walkStep (OathKernel.reg false ρ)) :=
    t.left.left.select t (d.select t.right.left t.right.right)
  exact q.fold (s := fun _ => walkStep) p w false (fun _ _ => by rw [reg_self])

theorem Val.route (code : Val r f) (v : Bool) :
    Val r (fun ρ => OathKernel.route (f ρ) (OathKernel.reg v ρ)) := by
  have u := Val.reg (r := r) (!v)
  have op := u.left.left
  have sub := u.right.right
  have a := sub.right.left
  have d := sub.right.right
  have out := op.select (.reg v) (op.left.select sub.left.left
    (op.left.left.select sub.left.right (op.left.left.left.select (a.pair d) (a.walk d))))
  have w : Val r (fun ρ => routeStep (OathKernel.reg v ρ) (OathKernel.reg (!v) ρ)) :=
    out.pair (u.right.left.left.pair sub.left)
  exact (code.fold (s := fun ρ => routeStep (OathKernel.reg v ρ)) .nil w (!v)
    (fun _ _ => by rw [reg_self,reg_other])).left

end OathKernel
