import OathKernel.Compactness

/- A total question asks for an answer with a continuation. A schedule
   presents candidate replies one at a time. The machine can either take
   the visible reply at the cursor or silently move the cursor forward. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Board (X A : Type) := X → A → X → Prop
def duel {X A : Type} (r : Board X A) : Trial X A :=
  ⟨fun _ => True,fun _ _ => True,r⟩

def Win {X A : Type} (r : Board X A) := Viable (duel r)
def Plays {X A : Type} (r : Board X A) := Horizon (duel r)

variable {X A : Type} {r : Board X A} {P : X → Prop} {x y : X} {i j n : Nat}

theorem duel_step : (duel r).step P x ↔ ∀ a, ∃ y, r x a y ∧ P y :=
  ⟨fun h a => h.2 a True.intro,fun h => ⟨True.intro,fun a _ => h a⟩⟩

theorem win_step : Win r x ↔ ∀ a, ∃ y, r x a y ∧ Win r y :=
  (viable_step ..).trans duel_step

theorem plays_step : Plays r (n+1) x ↔ ∀ a, ∃ y, r x a y ∧ Plays r n y :=
  duel_step

theorem win_by (h : ∀ x, P x → ∀ a, ∃ y, r x a y ∧ P y) (p : P x) : Win r x :=
  ⟨P,fun x a => duel_step.mpr (h x a),p⟩

def broadcast : System Unit Bool Unit :=
  ⟨fun _ e _ => ∃ a, e = some a,fun _ _ => True⟩

def Answers (S : System X Bool Unit) (x : X) := Pass S broadcast Eq 1 x ()
def Tried (S : System X Bool Unit) (n : Nat) (x : X) :=
  Horizon (trial S broadcast Eq 1) n (here x)

variable {S : System X Bool Unit} {b : Bool}

theorem broadcast_step {Q : Position X Unit → Prop} (done : S.done x ()) :
    (trial S broadcast Eq 1).step Q (here x) ↔
      ∀ a, ∃ y l, Path S x l [a] y ∧ Q (here y) := by
  constructor
  · intro h a
    obtain ⟨⟨z,⟨⟩,j⟩,⟨_,lt,l,p,_⟩,q⟩ := h.2 (some a,()) ⟨a,rfl⟩
    have eq : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst j
    exact ⟨z,l,p,q⟩
  intro h
  refine ⟨⟨Nat.zero_lt_succ _,fun _ => .inl ⟨(),True.intro⟩,?_⟩,?_⟩
  · rintro ⟨⟩ _
    exact ⟨(),⟨x,0,.nil,done⟩,rfl⟩
  rintro ⟨e,⟨⟩⟩ ⟨a,eq⟩
  change e = some a at eq
  subst e
  obtain ⟨y,l,p,q⟩ := h a
  have lt : 0 < l := by
    cases l with
    | zero => have bad := p.zero.2; contradiction
    | succ => exact Nat.zero_lt_succ _
  exact ⟨here y,⟨rfl,Nat.zero_lt_succ _,l,p,by rw [Nat.mul_one]; exact lt⟩,q⟩

theorem answers_step (done : S.done x ()) :
    Answers S x ↔ ∀ a, ∃ y l, Path S x l [a] y ∧ Answers S y := by
  simp only [Answers,pass_best]
  exact (viable_step _ (here x)).trans (broadcast_step done)

theorem tried_step (done : S.done x ()) :
    Tried S (n+1) x ↔ ∀ a, ∃ y l, Path S x l [a] y ∧ Tried S n y :=
  broadcast_step done

theorem answers_by (done : ∀ x, S.done x ())
    (h : ∀ x, P x → ∀ a, ∃ y l, Path S x l [a] y ∧ P y) (p : P x) :
    Answers S x := by
  apply (pass_best ..).mpr
  refine ⟨fun z => z.credit = 0 ∧ P z.src,?_,rfl,p⟩
  rintro ⟨a,⟨⟩,i⟩ ⟨e,v⟩
  change i = 0 at e
  subst i
  apply (broadcast_step (done a)).mpr
  intro b
  obtain ⟨y,l,t,q⟩ := h _ v b
  exact ⟨y,l,t,rfl,q⟩

/- There are at most two transitions out of a state: at most one silent
   and at most one visible, and the label determines the successor. -/
def BinaryTurns (S : System X Bool Unit) :=
  (∀ x e y z, S.turn x e y → S.turn x e z → y = z) ∧
  (∀ x b c y z, S.turn x (some b) y → S.turn x (some c) z → b = c)

structure Schedule (X : Type) where
  rotate : X → Nat → Prop
  offer : X → Nat → Bool → X → Prop
  reaches : ∀ {x i a y}, offer x i a y → ∀ j, j < i → rotate x j
  unique : ∀ {x i a y b z}, offer x i a y → offer x i b z → a = b ∧ y = z

def Schedule.raw (D : Schedule X) : System (X × Nat) Bool Unit where
  done _ _ := True
  turn u e v := match e with
    | none => D.rotate u.1 u.2 ∧ v = (u.1,u.2+1)
    | some a => D.offer u.1 u.2 a v.1 ∧ v.2 = 0

def Schedule.presents (D : Schedule X) (r : Board X Bool) :=
  ∀ x a y, (∃ i, D.offer x i a y) ↔ r x a y

variable {D : Schedule X} {s : Board X Bool} {v w : X × Nat}

theorem Schedule.binary (D : Schedule X) : BinaryTurns D.raw := by
  constructor
  · intro u e v w p q
    cases e with
    | none => exact p.2.trans q.2.symm
    | some a => exact Prod.ext (D.unique p.1 q.1).2 (p.2.trans q.2.symm)
  exact fun _ _ _ _ _ p q => (D.unique p.1 q.1).1

theorem Schedule.silent (p : Path D.raw v n [] w) : v.1 = w.1 := by
  generalize e : ([] : List Bool) = u at p
  induction p with
  | nil => rfl
  | @cons _ _ _ a _ _ h _ ih =>
    cases a with
    | none => exact (congrArg Prod.fst h.2.symm).trans (ih e)
    | some => contradiction

theorem Schedule.visible (p : Path D.raw v n [b] w) : ∃ i, D.offer v.1 i b w.1 := by
  generalize e : [b] = u at p
  induction p with
  | nil => contradiction
  | @cons _ _ _ a _ tail h q ih =>
    cases a with
    | none =>
      rw [h.2] at ih
      exact ih e
    | some a =>
      change b :: [] = a :: tail at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      rw [← Schedule.silent q]
      exact ⟨_,h.1⟩

theorem Schedule.seek (ok : ∀ j, j < i → D.rotate x j) :
    Path D.raw (x,0) i [] (x,i) := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    exact (ih (fun _ lt => ok _ (Nat.lt_succ_of_lt lt))).join
      (Path.one (e := none) ⟨ok _ (Nat.lt_succ_self _),rfl⟩)

theorem Schedule.presents.path (d : D.presents s) (h : s x b y) :
    ∃ n, Path D.raw (x,0) n [b] (y,0) := by
  obtain ⟨i,p⟩ := (d _ _ _).mpr h
  exact ⟨i+1,(Schedule.seek (D.reaches p)).join (Path.one (e := some b) ⟨p,rfl⟩)⟩

theorem Schedule.presents.edge (d : D.presents s) (p : Path D.raw v n [b] w) :
    s v.1 b w.1 := (d ..).mp (Schedule.visible p)

theorem Schedule.presents.exact (d : D.presents s) (x : X) :
    Answers D.raw (x,0) ↔ Win s x := by
  constructor
  · intro h
    refine win_by (P := fun y => ∃ i, Answers D.raw (y,i)) ?_ ⟨0,h⟩
    rintro y ⟨i,p⟩ b
    obtain ⟨v,l,t,q⟩ := (answers_step (S := D.raw) True.intro).mp p b
    exact ⟨_,d.edge t,v.2,q⟩
  intro h
  refine answers_by (P := fun y => y.2 = 0 ∧ Win s y.1) (fun _ => True.intro) ?_ ⟨rfl,h⟩
  rintro ⟨y,i⟩ ⟨e,p⟩ b
  change i = 0 at e
  subst i
  obtain ⟨z,t,q⟩ := win_step.mp p b
  obtain ⟨l,u⟩ := d.path t
  exact ⟨_,l,u,rfl,q⟩

theorem Schedule.presents.finite (d : D.presents s) (n : Nat) :
    (∀ v, Tried D.raw n v → Plays s n v.1) ∧
    (∀ x, Plays s n x → Tried D.raw n (x,0)) := by
  induction n with
  | zero => exact ⟨fun _ _ => True.intro,fun _ _ => True.intro⟩
  | succ n ih =>
    constructor
    · intro v p
      apply plays_step.mpr
      intro b
      obtain ⟨w,l,u,q⟩ := (tried_step (S := D.raw) True.intro).mp p b
      exact ⟨_,d.edge u,ih.1 w q⟩
    intro x h
    apply (tried_step (S := D.raw) True.intro).mpr
    intro b
    obtain ⟨y,t,q⟩ := plays_step.mp h b
    obtain ⟨l,u⟩ := d.path t
    exact ⟨_,l,u,ih.2 _ q⟩

theorem Schedule.presents.tried (d : D.presents s) (n : Nat) (x : X) :
    Tried D.raw n (x,0) ↔ Plays s n x :=
  ⟨(d.finite n).1 _,(d.finite n).2 _⟩

end OathKernel
