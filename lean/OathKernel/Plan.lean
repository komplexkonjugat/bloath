import OathKernel.Dense

/- A fixed formula for any board supplied at the public address. For
   each history h and question a, identify a legal pair of positions y,z.
   Record z at (a,h), and require every record at h to equal y. The same
   syntax is read once with a single table and once with extensions. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Tree

def boardAt (p : Predicate) : Game := fun x a y => p (triple x a y)
def gameTable (r : Game) : Predicate := fun t => r t.left t.right.left t.right.right
def recordAt (h y : Tree) := Tree.fork .nil (.fork h y)

def Plan (p V : Predicate) (x : Tree) := ∀ h a, ∃ y z,
  p (triple y a z) ∧ V (.fork (.fork a h) z) ∧ (h = .nil → y = x) ∧
    ∀ b, V (.fork h b) → b = y

def LocalPlan {W : Type} {p : Predicate} (K : Worlds W p) (x : Tree) (w : W) :=
  ∀ h a, Often K w (fun v => ∃ y z,
    p (triple y a z) ∧ Often K v (Known K true (recordAt (.fork a h) z)) ∧
    (h = .nil → y = x) ∧ ∀ b, Often K v (fun t =>
      Often K t (Known K false (recordAt h b)) ∨ b = y))

def Template (c : Tree) :=
  (∀ q x, truth 0 q c x ↔ Plan (rest q) (first q) x) ∧
  (∀ {W : Type} {p : Predicate} (K : Worlds W p) (x : Tree) (w : W),
    Dense K true c x w ↔ LocalPlan K x w)

variable {W : Type} {p : Predicate} {K : Worlds W p} {v w : W} {s : Bool}
  {c d x : Tree} {A B : Prop}

theorem dense_fixed (t : A ∨ ¬A) : Often K w (fun _ => ¬A ∨ B) ↔ (A → B) := by
  constructor
  · intro h a
    obtain ⟨_,_,u⟩ := h.now
    exact u.resolve_left (fun f => f a)
  exact fun h => Often.of_persistent _ (fun _ _ => t.elim (fun a => .inr (h a)) Or.inl)

theorem fixed_equality (y z : Tree) :
    Often K w (fun _ => Asserts false (x = .nil) ∨ Asserts true (y = z)) ↔
      (x = .nil → y = z) :=
  dense_fixed (Decidable.em _)

def planText (e r g y m b : Tree) :=
  node 3 (node 4 (node 0 (node 5 e oracleCode)
    (node 0 (node 5 r oracleCode)
    (node 0 (node 2 (node 5 g equalCode) (node 5 y equalCode))
      (node 3 (node 2 (node 5 m oracleCode) (node 5 b equalCode)) .nil)))) .nil) .nil

theorem at_equal (q : Predicate) (x : Tree) : truth 0 q equalCode x ↔ x.left = x.right := by
  change leafCase q (key 0) x ↔ _
  simp [leafCase,key]

theorem at_and (q : Predicate) : truth 0 q (node 0 c d) x ↔ truth 0 q c x ∧ truth 0 q d x := by
  rw [node,first_order_truth]; rfl

theorem at_imp (q : Predicate) : truth 0 q (node 2 c d) x ↔ (truth 0 q c x → truth 0 q d x) := by
  rw [node,first_order_truth]; rfl

theorem at_all (q : Predicate) : truth 0 q (node 3 c .nil) x ↔ ∀ a, truth 0 q c (.fork a x) := by
  rw [node,first_order_truth]; rfl

theorem at_ex (q : Predicate) : truth 0 q (node 4 c .nil) x ↔ ∃ a, truth 0 q c (.fork a x) := by
  rw [node,first_order_truth]; rfl

theorem at_pull (q : Predicate) : truth 0 q (node 5 c d) x ↔ truth 0 q d (route c x) := by
  rw [node,first_order_truth]; rfl

theorem fixed_plan : ∃ c, Template c := by
  have pair := Routed.input.left
  have h := Routed.input.right.left.left
  have a := Routed.input.right.left.right
  have previous := Routed.input.right.right.left.left
  obtain ⟨e,he⟩ := (Routed.constant (key 1)).pair (pair.left.triple a pair.right)
  obtain ⟨r,hr⟩ := Routed.nil.pair ((a.pair h).pair pair.right)
  obtain ⟨g,hg⟩ := h.pair .nil
  obtain ⟨y,hy⟩ := pair.left.pair Routed.input.right.right
  obtain ⟨m,hm⟩ := Routed.nil.pair (previous.pair Routed.input.left)
  obtain ⟨b,hb⟩ := Routed.input.left.pair Routed.input.right.left.left
  refine ⟨planText e r g y m b,?_,?_⟩
  · intro q x
    simp only [planText,at_all,at_ex,at_and,at_imp,at_pull,oracle_truth,at_equal,
      he,hr,hg,hy,hm,hb,Tree.left.eq_2,Tree.right.eq_2]
    constructor
    · intro u i j
      obtain ⟨v,f⟩ := u (.fork i j)
      exact ⟨v.left,v.right,f⟩
    intro u i
    obtain ⟨z,t,f⟩ := u i.left i.right
    exact ⟨.fork z t,f⟩
  intro W p K x w
  simp only [planText,dense_all,dense_ex,dense_and,dense_imp,dense_pull,
    he,hr,hg,hy,hm,hb,dense_supplied,dense_equal,Tree.left.eq_2,Tree.right.eq_2,
    fixed_equality]
  simp only [dense_read]
  constructor
  · intro u i j
    apply (u (.fork i j)).map
    rintro v ⟨t,a⟩
    exact ⟨t.left,t.right,a⟩
  intro u i
  apply (u i.left i.right).map
  rintro v ⟨z,t,f⟩
  exact ⟨.fork z t,f⟩

end OathKernel
