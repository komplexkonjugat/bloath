import OathKernel.Stack

/- Unbounded slots for the mathematical expression language. Names are
   bounded even here. Every reference fits in the wire format whenever
   the block fits in the ordinary row limit. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000

def Few (r : Nat) (u : Row) :=
  (u.op = 1 → u.a < 2) ∧ (u.op = 6 → u.d < 2) ∧
  (u.op = 13 ∨ u.op = 14 → u.b < 2) ∧ (u.op = 15 → u.b = 0) ∧
  (u.op = 18 ∨ u.op = 19 → u.b < r)

structure RowOK (r : Nat) (t : Table) (u : Row) : Prop where
  tag : u.op < 16 ∨ u.op = 18 ∨ u.op = 19
  sort : arity t u.expr = true
  names : Few r u
  size : t.size ≤ cap → u.small

inductive Block (r : Nat) : Table → List Row → Table → Prop where
  | nil {t} : Block r t [] t
  | next {t u rs v} : RowOK r t u → Block r (add t u.expr) rs v → Block r t (u::rs) v

variable {r i j k : Nat} {t v w : Table} {rs ss : List Row} {a : Row}
  {P Q R S : Table → Nat → Prop} {h : Head}

theorem Block.join (u : Block r t rs v) (z : Block r v ss w) :
    Block r t (rs ++ ss) w := by
  induction u with
  | nil => exact z
  | next l _ ih => exact .next l (ih z)

theorem Block.more (u : Block r t rs v) (s : List Row) :
    readNodes t (rs ++ s) = readNodes v s := by
  induction u with
  | nil => rfl
  | next ok _ ih =>
    rw [List.cons_append, readNodes, ite_eq_left ok.tag, ite_eq_left ok.sort]
    exact ih

theorem Block.keep (u : Block r t rs v) (lt : i < t.size) : peek v i = peek t i := by
  induction u with
  | nil => rfl
  | next _ _ ih =>
    rw [ih (by rw [add, Array.size_push]; exact Nat.lt_succ_of_lt lt), old_peek (Nat.ne_of_lt lt)]

theorem Block.few (u : Block r t rs v) : ∀ a ∈ rs, Few r a := by
  induction u with
  | nil => intro _ h; contradiction
  | next ok _ ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl | m
    · exact ok.names
    exact ih _ m

theorem Block.small (u : Block r t rs v) (le : t.size + rs.length ≤ cap) : Small rs := by
  induction u with
  | nil => intro _ h; contradiction
  | next ok _ ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl | m
    · exact ok.size (Nat.le_trans (Nat.le_add_right ..) le)
    apply ih _ a m
    rw [add, Array.size_push, Nat.succ_add]
    exact le

theorem Block.size (u : Block r t rs v) : v.size = t.size + rs.length := by
  induction u with
  | nil => rfl
  | next _ _ ih => rw [ih, add, Array.size_push, Nat.succ_add, List.length_cons, Nat.add_succ]

def Stays (r : Nat) (v : Table) (i : Nat) (P : Table → Nat → Prop) :=
  ∀ {w xs}, Block r v xs w → P w i

def Emits (r : Nat) (P : Table → Nat → Prop) :=
  ∀ t, ∃ rs v i, Block r t rs v ∧ Stays r v i P

theorem Stays.now (p : Stays r v i P) : P v i := p .nil

theorem Stays.after (p : Stays r v i P) (u : Block r v rs w) : Stays r w i P :=
  fun x => p (u.join x)

theorem Emits.change (e : Emits r P) (f : ∀ {w i}, P w i → Q w i) : Emits r Q := by
  intro t
  obtain ⟨xs, v, i, u, p⟩ := e t
  exact ⟨_,_,_,u,fun x => f (p x)⟩

def Latest (t w : Table) (i : Nat) (h : Head) :=
  hd w i = h ∧ fr w i = relMask t h

theorem Block.latest (u : Block r (add t h) ss w) : Latest t w t.size h := by
  have lt : t.size < (add t h).size := by rw [add,Array.size_push]; exact Nat.lt_succ_self _
  simp [Latest, hd, fr, u.keep lt, new_peek]

theorem Emits.none (a : Row) (ok : ∀ t, RowOK r t a)
    (done : ∀ {t w i}, Latest t w i a.expr → P w i) : Emits r P := by
  intro t
  exact ⟨[a],_,t.size,.next (ok t) .nil,fun x => done x.latest⟩

theorem Emits.one (p : Emits r P) (make : Nat → Row)
    (ok : ∀ {t i}, P t i → RowOK r t (make i))
    (done : ∀ {t w i k}, P t i → P w i → Latest t w k (make i).expr → Q w k) :
    Emits r Q := by
  intro t
  obtain ⟨_,v,i,u,e⟩ := p t
  have valid := ok e.now
  refine ⟨_,_,v.size,u.join (.next valid .nil),fun x => ?_⟩
  exact done e.now (e (.next valid x)) x.latest

theorem Emits.two (p : Emits r P) (q : Emits r Q) (make : Nat → Nat → Row)
    (ok : ∀ {t i j}, P t i → Q t j → RowOK r t (make i j))
    (done : ∀ {t w i j k}, P t i → Q t j → P w i → Q w j →
      Latest t w k (make i j).expr → R w k) :
    Emits r R := by
  intro t
  obtain ⟨_,v,i,u,e⟩ := p t
  obtain ⟨_,w,j,a,f⟩ := q v
  have z : Stays r w i P := e.after a
  have valid := ok z.now f.now
  refine ⟨_,_,w.size,(u.join a).join (.next valid .nil),fun x => ?_⟩
  exact done z.now f.now (z (.next valid x)) (f (.next valid x)) x.latest

theorem Emits.three (p : Emits r P) (q : Emits r Q) (d : Emits r R)
    (make : Nat → Nat → Nat → Row)
    (ok : ∀ {t i j l}, P t i → Q t j → R t l → RowOK r t (make i j l))
    (done : ∀ {t w i j l k}, P w i → Q w j → R w l → Latest t w k (make i j l).expr → S w k) :
    Emits r S := by
  intro t
  obtain ⟨_,v,i,u,e⟩ := p t
  obtain ⟨_,w,j,a,f⟩ := q v
  obtain ⟨_,z,l,m,g⟩ := d w
  have b : Stays r z i P := e.after (a.join m)
  have c : Stays r z j Q := f.after m
  have valid := ok b.now c.now g.now
  refine ⟨_,_,z.size,((u.join a).join m).join (.next valid .nil),fun x => ?_⟩
  exact done (b (.next valid x)) (c (.next valid x)) (g (.next valid x)) x.latest

structure DataAt (f : Env → Tree) (t : Table) (i : Nat) : Prop where
  typed : value t i
  depth : ∀ fuel, depthAt t fuel i = 0
  reads : ∀ {ω d}, Model ω t d → ∀ ρ, (d i ρ).1 = f ρ

def Limited (back : Bool) (vs : List Nat) (n : Nat) (t : Table) (i : Nat) :=
  if back then Within t vs n i else ∀ fuel, depthAt t fuel i ≤ n

structure PropAt (b : Bool) (vs : List Nat) (n : Nat) (F : Relations → Env → Prop)
    (t : Table) (i : Nat) : Prop where
  typed : formula t i
  scope : ∀ j, j ∉ vs → absent t i j
  rank : Limited b vs n t i
  reads : ∀ {ω d}, Model ω t d → ∀ ρ, (d i ρ).2 ↔ F ω ρ

theorem DataAt.word {f : Env → Tree} (p : DataAt f t i) (le : t.size ≤ cap) :
    i < 65536 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (value_lt p.typed)) le)

theorem PropAt.word {b : Bool} {vs : List Nat} {n : Nat} {F : Relations → Env → Prop}
    (p : PropAt b vs n F t i) (le : t.size ≤ cap) : i < 65536 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (formula_lt p.typed)) le)

end OathKernel
