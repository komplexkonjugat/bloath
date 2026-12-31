import OathKernel.TwoData

/- Logical constructors for expression blocks. The same derivation can
   track a bound on depth or a bound on the height of active scopes. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def Form (r : Nat) (b : Bool) (vs : List Nat) (n : Nat) (F : Relations → Env → Prop) :=
  Emits r (PropAt b vs n F)

variable {b : Bool} {vs : List Nat} {n i j k r : Nat} {t : Table}
  {F G : Relations → Env → Prop} {f g : Env → Tree}

theorem Limited.atomic (a : atomic (hd t i)) (dep : ∀ l, depthAt t l i = 0) :
    Limited b vs n t i := by
  cases b
  · intro l; rw [dep]; exact Nat.zero_le _
  exact Within.atom a

theorem Limited.pair (p : Limited b vs n t i) (q : Limited b vs n t j)
    (e : hd t k = .conj i j ∨ hd t k = .disj i j ∨ hd t k = .imp i j) :
    Limited b vs n t k := by
  cases b
  · intro l
    cases l with
    | zero => exact Nat.zero_le _
    | succ l =>
      rcases e with h|h|h <;> rw [depthAt,h] <;> exact Nat.max_le.mpr ⟨p l,q l⟩
  exact Within.pair e p q

theorem Limited.tree (p : Limited b vs n t i)
    (e : hd t k = .all i j ∨ hd t k = .ex i j) : Limited b vs n t k := by
  cases b
  · intro l
    cases l with
    | zero => exact Nat.zero_le _
    | succ l => rcases e with h|h <;> rw [depthAt,h] <;> exact p l
  exact Within.tree e p

theorem Limited.bind (p : Limited b (j::vs) n t i)
    (e : hd t k = .hide i j) : Limited b vs (n+1) t k := by
  cases b
  · intro l
    cases l with
    | zero => exact Nat.zero_le _
    | succ l => rw [depthAt,e]; exact Nat.succ_le_succ (p l)
  exact Within.push e p

theorem Form.congr (p : Form r b vs n F) (e : ∀ ω ρ, F ω ρ ↔ G ω ρ) : Form r b vs n G :=
  Emits.change p (fun u => ⟨u.typed,u.scope,u.rank,fun m ρ => (u.reads m ρ).trans (e _ _)⟩)

theorem Form.bot : Form r b vs n (fun _ _ => False) := by
  apply Emits.none {op := 8}
  · intro t
    exact ⟨.inl (by decide), rfl, by simp [Few], fun _ => by simp [Row.small]⟩
  intro t w i a
  have e : hd w i = .bot := a.1
  have zero : fr w i = 0 := a.2
  exact ⟨by rw [formula,e],fun j _ => by rw [absent,zero,hit_zero],
    .atomic (by rw [e]; rfl) (by intro l; cases l <;> simp [depthAt,depthStep,e]),
    fun m _ => by rw [m.atHead e]; rfl⟩

theorem Form.eq (p : Val r f) (q : Val r g) : Form r b vs n (fun _ ρ => f ρ = g ρ) := by
  apply Emits.two p q (fun i j => {op := 9, a := i, b := j})
  · intro t i j u v
    exact ⟨.inl (of_decide_eq_true rfl),Bool.and_eq_true_iff.mpr ⟨u.typed,v.typed⟩,
      by simp [Few], fun h => by simp [Row.small,u.word h,v.word h]⟩
  intro t w i j k _ _ u v a
  have e : hd w k = .eq i j := a.1
  have zero : fr w k = 0 := a.2
  exact ⟨by rw [formula,e],fun l _ => by rw [absent,zero,hit_zero],
    .atomic (by rw [e]; rfl) (by intro l; cases l <;>
      simp only [depthAt,depthStep,e,u.depth,v.depth,Nat.max_self]),
    fun m _ => by simp only [m.atHead e,meaning,u.reads m,v.reads m]⟩

theorem Form.external (p : Val r f) : Form r b vs n (fun ω ρ => ω 0 (f ρ)) := by
  apply Emits.one p (fun i => {op := 15, a := i})
  · intro t i u
    exact ⟨.inl (of_decide_eq_true rfl),u.typed,by simp [Few],fun h => by simp [Row.small,u.word h]⟩
  intro t w i j _ u a
  have e : hd w j = .atom i 0 := a.1
  have zero : fr w j = 0 := a.2
  exact ⟨by rw [formula,e],fun l _ => by rw [absent,zero,hit_zero],
    .atomic (by rw [e]; rfl) (by intro l; cases l <;> simp [depthAt,depthStep,e,u.depth]),
    fun m _ => by simp only [m.atHead e,meaning,u.reads m]⟩

theorem Form.probe (p : Val r f) (slot : j ∈ vs) (bound : j < r) (capR : r ≤ 64) :
    Form r b vs n (fun _ ρ => ρ.2 j (f ρ)) := by
  have lt := Nat.lt_of_lt_of_le bound capR
  apply Emits.one p (fun i => {op := 18, a := i, b := j})
  · intro t i u
    exact ⟨.inr (.inl rfl), Bool.and_eq_true_iff.mpr ⟨u.typed,decide_eq_true lt⟩,
      by simp [Few, bound],fun h => by simp [Row.small,u.word h,Nat.lt_trans lt (by decide : 64 < 65536)]⟩
  intro t w i z _ u a
  have e : hd w z = .probe i j := a.1
  have mask : fr w z = single j := a.2
  refine ⟨by rw [formula,e],?_,
    .atomic (by rw [e]; rfl) (by intro l; cases l <;> simp [depthAt,depthStep,e,u.depth]),
    fun m _ => by simp only [m.atHead e,meaning,u.reads m]⟩
  intro k absentK
  rw [absent,mask,hit_single lt,decide_eq_false_iff_not]
  exact fun eq => absentK (eq ▸ slot)

theorem Form.and (p : Form r b vs n F) (q : Form r b vs n G) :
    Form r b vs n (fun ω ρ => F ω ρ ∧ G ω ρ) := by
  apply Emits.two p q (fun i j => {op := 10, a := i, b := j})
  · intro t i j u v
    exact ⟨.inl (of_decide_eq_true rfl),Bool.and_eq_true_iff.mpr ⟨u.typed,v.typed⟩,
      by simp [Few],fun h => by simp [Row.small,u.word h,v.word h]⟩
  intro t w i j k l d u v a
  have e : hd w k = .conj i j := a.1
  have mask : fr w k = union (fr t i) (fr t j) := a.2
  refine ⟨by rw [formula,e],?_,u.rank.pair v.rank (.inl e),
    fun m _ => by simp only [m.atHead e,meaning,u.reads m,v.reads m]⟩
  intro z nz
  rw [absent,mask,hit_union,Bool.or_eq_false_iff]
  exact ⟨l.scope _ nz,d.scope _ nz⟩

theorem Form.or (p : Form r b vs n F) (q : Form r b vs n G) :
    Form r b vs n (fun ω ρ => F ω ρ ∨ G ω ρ) := by
  apply Emits.two p q (fun i j => {op := 11, a := i, b := j})
  · intro t i j u v
    exact ⟨.inl (of_decide_eq_true rfl),Bool.and_eq_true_iff.mpr ⟨u.typed,v.typed⟩,
      by simp [Few],fun h => by simp [Row.small,u.word h,v.word h]⟩
  intro t w i j k l d u v a
  have e : hd w k = .disj i j := a.1
  have mask : fr w k = union (fr t i) (fr t j) := a.2
  refine ⟨by rw [formula,e],?_,u.rank.pair v.rank (.inr (.inl e)),
    fun m _ => by simp only [m.atHead e,meaning,u.reads m,v.reads m]⟩
  intro z nz
  rw [absent,mask,hit_union,Bool.or_eq_false_iff]
  exact ⟨l.scope _ nz,d.scope _ nz⟩

theorem Form.imp (p : Form r b vs n F) (q : Form r b vs n G) :
    Form r b vs n (fun ω ρ => F ω ρ → G ω ρ) := by
  apply Emits.two p q (fun i j => {op := 12, a := i, b := j})
  · intro t i j u v
    exact ⟨.inl (of_decide_eq_true rfl),Bool.and_eq_true_iff.mpr ⟨u.typed,v.typed⟩,
      by simp [Few],fun h => by simp [Row.small,u.word h,v.word h]⟩
  intro t w i j k l d u v a
  have e : hd w k = .imp i j := a.1
  have mask : fr w k = union (fr t i) (fr t j) := a.2
  refine ⟨by rw [formula,e],?_,u.rank.pair v.rank (.inr (.inr e)),
    fun m _ => by simp only [m.atHead e,meaning,u.reads m,v.reads m]⟩
  intro z nz
  rw [absent,mask,hit_union,Bool.or_eq_false_iff]
  exact ⟨l.scope _ nz,d.scope _ nz⟩

theorem Form.iff (p : Form r b vs n F) (q : Form r b vs n G) :
    Form r b vs n (fun ω ρ => F ω ρ ↔ G ω ρ) :=
  ((p.imp q).and (q.imp p)).congr (fun _ _ => iff_iff_implies_and_implies.symm)

theorem Form.all (p : Form r b vs n F) (j : Bool) :
    Form r b vs n (fun ω ρ => ∀ x, F ω (set ρ j.toNat x)) := by
  apply Emits.one p (fun i => {op := 13, a := i, b := j.toNat})
  · intro t i u
    exact ⟨.inl (of_decide_eq_true rfl), Bool.and_eq_true_iff.mpr
      ⟨u.typed,decide_eq_true (Nat.lt_trans j.toNat_lt (by decide : 2 < 64))⟩,
      by simp [Few,j.toNat_lt],fun h => by simp [Row.small,u.word h,
        Nat.lt_trans j.toNat_lt (by decide : 2 < 65536)]⟩
  intro t w i z y u a
  have e : hd w z = .all i j.toNat := a.1
  have mask : fr w z = fr t i := a.2
  exact ⟨by rw [formula,e],fun l nl => by rw [absent,mask]; exact y.scope _ nl,
    u.rank.tree (.inl e), fun m _ => by simp only [m.atHead e,meaning,u.reads m]⟩

theorem Form.ex (p : Form r b vs n F) (j : Bool) :
    Form r b vs n (fun ω ρ => ∃ x, F ω (set ρ j.toNat x)) := by
  apply Emits.one p (fun i => {op := 14, a := i, b := j.toNat})
  · intro t i u
    exact ⟨.inl (of_decide_eq_true rfl), Bool.and_eq_true_iff.mpr
      ⟨u.typed,decide_eq_true (Nat.lt_trans j.toNat_lt (by decide : 2 < 64))⟩,
      by simp [Few,j.toNat_lt],fun h => by simp [Row.small,u.word h,
        Nat.lt_trans j.toNat_lt (by decide : 2 < 65536)]⟩
  intro t w i z y u a
  have e : hd w z = .ex i j.toNat := a.1
  have mask : fr w z = fr t i := a.2
  exact ⟨by rw [formula,e],fun l nl => by rw [absent,mask]; exact y.scope _ nl,
    u.rank.tree (.inr e), fun m _ => by simp only [m.atHead e,meaning,u.reads m]⟩

theorem Form.hide (p : Form r b (j::vs) n F) (bound : j < r) (capR : r ≤ 64) :
    Form r b vs (n+1) (fun ω ρ => ∃ q, F ω (bindRel ρ j q)) := by
  have lt := Nat.lt_of_lt_of_le bound capR
  apply Emits.one p (fun i => {op := 19, a := i, b := j})
  · intro t i u
    exact ⟨.inr (.inr rfl), Bool.and_eq_true_iff.mpr ⟨u.typed,decide_eq_true lt⟩,
      by simp [Few,bound],fun h => by simp [Row.small,u.word h,Nat.lt_trans lt (by decide : 64 < 65536)]⟩
  intro t w i z y u a
  have e : hd w z = .hide i j := a.1
  have mask : fr w z = clear (fr t i) j := a.2
  refine ⟨by rw [formula,e],?_,u.rank.bind e,fun m _ => by simp only [m.atHead e,meaning,u.reads m]⟩
  intro k nz
  rw [absent,mask,clear_bit]
  by_cases eq : k = j
  · exact .inl eq
  exact .inr (y.scope _ (by simp [eq,nz]))

theorem Form.pop (p : Form r true vs (n+1) F) (free : j ∉ vs) :
    Form r true (j::vs) n F := by
  apply Emits.change p
  intro w i u
  exact ⟨u.typed,fun l h => u.scope _ (fun g => h (.tail _ g)),
    Within.pop (.inl (u.scope j free)) u.rank,u.reads⟩

end OathKernel
