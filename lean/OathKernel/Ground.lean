import OathKernel.Specialize
import OathKernel.Numerical

/- A batch may read a candidate function at arbitrary trees. A leaf
   chooses ground instances of the defining equations. Semantic consequence
   at a leaf permits unrestricted reasoning from those instances. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 950000

def DrainEquation (d : Tree → Tree) : Tree → Prop
  | .nil => d .nil = .nil
  | .fork l r => d (.fork l r) = d r

def batchCapacity (k : Nat) : List Nat → Nat
  | [] => k
  | w :: ws => (w+1) * batchCapacity k ws

inductive Batches (k : Nat) : List Nat → Type where
  | stop (xs : List Tree) : xs.length ≤ k → Batches k []
  | read {w ws} (xs : List Tree) : xs.length ≤ w →
      (List Tree → Batches k ws) → Batches k (w::ws)

def Batches.leaf {k : Nat} (d : Tree → Tree) : {ws : List Nat} → Batches k ws → List Tree
  | _, .stop xs _ => xs
  | _, .read xs _ next => leaf d (next (xs.map d))

def Establishes {k : Nat} {ws : List Nat} (p : Batches k ws) (t : Tree) :=
  ∀ d, (∀ x ∈ p.leaf d, DrainEquation d x) → d t = .nil

def cutValue (i : Nat) (x : Tree) : Tree :=
  if i ≤ width x then highBit else .nil

variable {k w i j a b h n c : Nat} {x t : Tree} {ws : List Nat} {xs : List Tree}

theorem cut_law : DrainEquation (cutValue i) x ↔ width x ≠ i := by
  cases x with
  | nil =>
    cases i with
    | zero => exact ⟨fun h => False.elim (by contradiction),fun h => False.elim (h rfl)⟩
    | succ i =>
      rw [DrainEquation,cutValue,width,ite_eq_right (Nat.not_succ_le_zero _)]
      exact ⟨fun _ => Nat.zero_ne_add_one i,fun _ => rfl⟩
  | fork l r =>
    rw [DrainEquation,width]
    rcases Nat.lt_trichotomy (width r+1) i with lt|eq|gt
    · have h := Nat.lt_trans (Nat.lt_succ_self _) lt
      rw [cutValue,cutValue,width,ite_eq_right (Nat.not_le.mpr lt),ite_eq_right (Nat.not_le.mpr h)]
      exact ⟨fun _ => Nat.ne_of_lt lt,fun _ => rfl⟩
    · subst i
      rw [cutValue,cutValue,width,ite_eq_left (Nat.le_refl _),ite_eq_right (Nat.not_succ_le_self _)]
      exact ⟨fun h => False.elim (by contradiction),fun h => False.elim (h rfl)⟩
    have e := Nat.le_of_lt_succ gt
    rw [cutValue,cutValue,width,ite_eq_left (Nat.le_of_lt gt),ite_eq_left e]
    exact ⟨fun _ => Nat.ne_of_gt gt,fun _ => rfl⟩

def Homogeneous (a c : Nat) (xs : List Tree) :=
  ∀ x ∈ xs, width x < a ∨ a+c ≤ width x

theorem Homogeneous.reply (p : Homogeneous a c xs) (lo : a ≤ i) (hi : i ≤ a+c) :
    xs.map (cutValue i) = xs.map (cutValue a) := by
  apply List.map_congr_left
  intro x hx
  rcases p x hx with l|r
  · rw [cutValue,cutValue,ite_eq_right (Nat.not_le.mpr (Nat.lt_of_lt_of_le l lo)),
      ite_eq_right (Nat.not_le.mpr l)]
  rw [cutValue,cutValue,ite_eq_left (Nat.le_trans hi r),ite_eq_left (Nat.le_trans (Nat.le_add_right ..) r)]

theorem split_tests (a c : Nat) (xs : List Tree) :
    Homogeneous a c xs ∨ ∃ u v x, xs = u ++ x::v ∧ a ≤ width x ∧ width x < a+c := by
  induction xs with
  | nil => exact .inl (fun _ h => False.elim (List.not_mem_nil h))
  | cons x xs ih =>
    rcases ih with ok|⟨u,v,y,rfl,h⟩
    · by_cases e : width x < a ∨ a+c ≤ width x
      · exact .inl (fun y m => (List.mem_cons.mp m).elim (fun h => h.symm ▸ e) (ok y))
      obtain ⟨l,r⟩ := not_or.mp e
      exact .inr ⟨[],xs,x,rfl,Nat.le_of_not_gt l,Nat.lt_of_not_ge r⟩
    exact .inr ⟨x::u,v,y,rfl,h⟩

theorem test_interval (a c : Nat) (bound : xs.length ≤ w) :
    ∃ b, a ≤ b ∧ b ≤ a+w*c ∧ Homogeneous b c xs := by
  induction w generalizing a xs with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)]
    exact ⟨a,Nat.le_refl _,Nat.le_add_right ..,fun _ e => False.elim (List.not_mem_nil e)⟩
  | succ w ih =>
    rcases split_tests a c xs with m|⟨u,v,x,rfl,_,short⟩
    · exact ⟨a,Nat.le_refl _,Nat.le_add_right ..,m⟩
    rw [List.length_append,List.length_cons,Nat.add_succ] at bound
    obtain ⟨b,lo,hi,l⟩ := ih (a+c) (xs := u++v) (by
      rw [List.length_append]; exact Nat.le_of_succ_le_succ bound)
    rw [Nat.succ_mul,Nat.add_comm (w*c),← Nat.add_assoc]
    refine ⟨b,Nat.le_trans (Nat.le_add_right ..) lo,hi,?_⟩
    intro y m
    rcases List.mem_append.mp m with e|e
    · exact l y (List.mem_append.mpr (.inl e))
    rcases List.mem_cons.mp e with rfl|e
    · exact .inl (Nat.lt_of_lt_of_le short lo)
    exact l y (List.mem_append.mpr (.inr e))

theorem Batches.miss (p : Batches k ws) (a : Nat) :
    ∃ i, a ≤ i ∧ i ≤ a+batchCapacity k ws ∧
      ∀ x ∈ p.leaf (cutValue i), DrainEquation (cutValue i) x := by
  induction p generalizing a with
  | stop xs len =>
    obtain ⟨b,lo,hi,test⟩ := test_interval a 1 len
    rw [Nat.mul_one] at hi
    refine ⟨b,lo,hi,?_⟩
    intro x h
    exact cut_law.mpr ((test x h).elim Nat.ne_of_lt Nat.ne_of_gt)
  | @read w ws xs len next ih =>
    let c := batchCapacity k ws
    obtain ⟨b,lo,hi,test⟩ := test_interval a c len
    obtain ⟨i,u,v,f⟩ := ih (xs.map (cutValue b)) b
    refine ⟨i,Nat.le_trans lo u,?_,?_⟩
    · rw [batchCapacity,Nat.succ_mul,← Nat.add_assoc]
      exact Nat.le_trans v (Nat.add_le_add_right hi _)
    rw [leaf,test.reply u v]
    exact f

theorem ground_lower (p : Batches k ws) (h : Establishes p t) :
    width t + 1 ≤ batchCapacity k ws := by
  obtain ⟨i,_,l,e⟩ := p.miss 0
  rw [Nat.zero_add] at l
  have wrong := h (cutValue i) e
  apply Nat.lt_of_not_ge
  intro short
  rw [cutValue,ite_eq_left (Nat.le_trans l short)] at wrong
  contradiction

end OathKernel
