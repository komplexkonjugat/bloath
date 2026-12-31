import OathKernel.Projection

/- A relocation changes only addresses. In particular slot zero and
   padding zero must be distinguished by the instruction using them. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000

structure IndexMap where
  atIndex : Nat → Nat
  short : ∀ i, i < 65536 → atIndex i < 65536

def IndexMap.same : IndexMap := ⟨id,fun _ => id⟩

def IndexMap.shift (start n : Nat) : IndexMap :=
  ⟨fun i => if start ≤ i ∧ i+n < 65536 then i+n else i, by
    intro i lt
    split
    · exact (by assumption : start ≤ i ∧ i+n < 65536).2
    exact lt⟩

theorem IndexMap.before {start i n : Nat} (h : i < start) :
    (shift start n).atIndex i = i := by
  simp only [shift, Nat.not_le.mpr h, false_and, ite_false]

theorem IndexMap.after {start i n : Nat} (a : start ≤ i) (b : i+n < 65536) :
    (shift start n).atIndex i = i+n := ite_eq_left ⟨a,b⟩

structure Maps where
  node : IndexMap
  sub : IndexMap
  fact : IndexMap

def Maps.same : Maps := ⟨.same,.same,.same⟩

inductive Place where
  | literal | node | sub | fact

def Place.address (m : Maps) : Place → IndexMap
  | .literal => .same
  | .node => m.node
  | .sub => m.sub
  | .fact => m.fact

structure Fields where
  a : Place := .literal
  b : Place := .literal
  c : Place := .literal
  d : Place := .literal
  e : Place := .literal
  f : Place := .literal

def Fields.move (s : Fields) (m : Maps) (r : Row) : Row :=
  ⟨r.op,(s.a.address m).atIndex r.a,(s.b.address m).atIndex r.b,
    (s.c.address m).atIndex r.c,(s.d.address m).atIndex r.d,
    (s.e.address m).atIndex r.e,(s.f.address m).atIndex r.f⟩

theorem Fields.short (s : Fields) (m : Maps) {r : Row} (h : r.small) : (s.move m r).small :=
  ⟨h.1,(s.a.address m).short _ h.2.1,(s.b.address m).short _ h.2.2.1,
    (s.c.address m).short _ h.2.2.2.1,(s.d.address m).short _ h.2.2.2.2.1,
    (s.e.address m).short _ h.2.2.2.2.2.1,(s.f.address m).short _ h.2.2.2.2.2.2⟩

theorem Place.same (x : Place) : x.address .same = .same := by cases x <;> rfl

theorem Fields.same (s : Fields) (r : Row) : s.move .same r = r := by
  simp only [move, Place.same, IndexMap.same, id_eq]

def Head.rename (g : IndexMap) : Head → Head
  | .fork x y => .fork (g.atIndex x) (g.atIndex y)
  | .left x => .left (g.atIndex x)
  | .right x => .right (g.atIndex x)
  | .sel x y z => .sel (g.atIndex x) (g.atIndex y) (g.atIndex z)
  | .fold x z s i => .fold (g.atIndex x) (g.atIndex z) (g.atIndex s) i
  | .eq x y => .eq (g.atIndex x) (g.atIndex y)
  | .conj p q => .conj (g.atIndex p) (g.atIndex q)
  | .disj p q => .disj (g.atIndex p) (g.atIndex q)
  | .imp p q => .imp (g.atIndex p) (g.atIndex q)
  | .all p i => .all (g.atIndex p) i
  | .ex p i => .ex (g.atIndex p) i
  | .atom x k => .atom (g.atIndex x) k
  | .probe x k => .probe (g.atIndex x) k
  | .hide p k => .hide (g.atIndex p) k
  | other => other

def Head.fields : Head → Fields
  | .bad | .nil | .var _ | .top | .bot => {}
  | .left _ | .right _ | .all .. | .ex .. | .atom .. | .probe .. | .hide .. =>
    {a := .node}
  | .fork .. | .eq .. | .conj .. | .disj .. | .imp .. => {a := .node,b := .node}
  | .sel .. | .fold .. => {a := .node,b := .node,c := .node}

def Plug.rename (g : IndexMap) (p : Plug) : Plug :=
  ⟨g.atIndex p.src,g.atIndex p.dst,p.v,g.atIndex p.arg⟩

def Fact.rename (g : IndexMap) (p : Fact) : Fact := ⟨g.atIndex p.a,g.atIndex p.b,p.used⟩

structure Renames (g : IndexMap) (t v : Table) : Prop where
  bound : ∀ i, i < t.size → g.atIndex i < v.size
  head : ∀ i, i < t.size → hd v (g.atIndex i) = (hd t i).rename g
  vars : ∀ i, i < t.size → fv v (g.atIndex i) = fv t i
  rels : ∀ i, i < t.size → fr v (g.atIndex i) = fr t i

variable {g : IndexMap} {t v w : Table} {h : Head} {i j : Nat}

theorem head_lt (e : hd t i = h) (good : h ≠ .bad) : i < t.size := by
  apply Nat.lt_of_not_ge
  intro p
  rw [hd,out_peek p] at e
  exact good e.symm

theorem Renames.atHead (u : Renames g t v) (e : hd t i = h) (good : h ≠ .bad := by intro; contradiction) :
    hd v (g.atIndex i) = h.rename g := by rw [u.head i (head_lt e good), e]

theorem Renames.val (u : Renames g t v) (p : value t i = true) :
    value v (g.atIndex i) = true := by
  rw [value, u.head _ (value_lt p)]
  unfold value at p
  cases a : hd t i <;> rw [a] at p <;> first | contradiction | rfl

theorem Renames.prop (u : Renames g t v) (p : formula t i = true) :
    formula v (g.atIndex i) = true := by
  rw [formula, u.head _ (formula_lt p)]
  unfold formula at p
  cases a : hd t i <;> rw [a] at p <;> first | contradiction | rfl

theorem Renames.fresh (u : Renames g t v) (lt : i < t.size) (p : OathKernel.fresh t i j) :
    OathKernel.fresh v (g.atIndex i) j := by rw [OathKernel.fresh,u.vars _ lt]; exact p

theorem Renames.absent (u : Renames g t v) (lt : i < t.size) (p : OathKernel.absent t i j) :
    OathKernel.absent v (g.atIndex i) j := by rw [OathKernel.absent,u.rels _ lt]; exact p

theorem Renames.sort (u : Renames g t v) (p : arity t h = true) :
    arity v (h.rename g) = true := by
  cases h <;> simp only [arity,Head.rename,Bool.and_eq_true] at *
  all_goals first | contradiction | exact p | exact u.val p |
    exact ⟨u.val p.1,u.val p.2⟩ | exact ⟨u.prop p.1,u.prop p.2⟩ |
    exact ⟨u.val p.1,p.2⟩ | exact ⟨u.prop p.1,p.2⟩ |
    exact ⟨⟨u.val p.1.1,u.val p.1.2⟩,u.val p.2⟩ |
    exact ⟨⟨⟨u.val p.1.1.1,u.val p.1.1.2⟩,u.val p.1.2⟩,p.2⟩

theorem Renames.masks (u : Renames g t v) (p : before t.size h) :
    mask v (h.rename g) = mask t h ∧ relMask v (h.rename g) = relMask t h := by
  cases h <;> simp only [before,Head.rename,mask,relMask] at *
  all_goals first | simp only [and_self] | skip
  all_goals first | (simp only [u.vars _ p,u.rels _ p,and_self]) |
    (simp only [u.vars _ p.1,u.vars _ p.2,u.rels _ p.1,u.rels _ p.2,and_self]) |
    (simp only [u.vars _ p.1,u.vars _ p.2.1,u.vars _ p.2.2,and_self])

theorem Renames.push (u : Renames g t v) (p : arity t h = true) (next : g.atIndex t.size = v.size) :
    Renames g (add t h) (add v (h.rename g)) := by
  have cell (i : Nat) (lt : i < t.size) : peek (add v (h.rename g)) (g.atIndex i) =
      peek v (g.atIndex i) := old_peek (Nat.ne_of_lt (u.bound i lt))
  obtain ⟨x,y⟩ := u.masks (arity_before p)
  constructor <;> intro i lt <;> rw [add, Array.size_push] at lt <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · rw [add, Array.size_push]; exact Nat.lt_succ_of_lt (u.bound _ l)
  · rw [next,add,Array.size_push]; exact Nat.lt_succ_self _
  · rw [hd,cell i l,hd,old_peek (Nat.ne_of_lt l)]; exact u.head _ l
  · rw [hd,next,new_peek,hd,new_peek]
  · rw [fv,cell i l,fv,old_peek (Nat.ne_of_lt l)]; exact u.vars _ l
  · rw [fv,next,new_peek,fv,new_peek]; exact x
  · rw [fr,cell i l,fr,old_peek (Nat.ne_of_lt l)]; exact u.rels _ l
  · rw [fr,next,new_peek,fr,new_peek]; exact y

theorem Head.fixed (h : Head) (p : before i h) (same : ∀ j, j < i → g.atIndex j = j) :
    h.rename g = h := by
  cases h <;> simp only [before,rename] at *
  all_goals first | rfl | rw [same _ p] | rw [same _ p.1,same _ p.2] |
    rw [same _ p.1,same _ p.2.1,same _ p.2.2]

theorem unchanged {ω : Relations} {d : Den} (m : Model ω t d) (le : t.size ≤ v.size)
    (e : ∀ i, i < t.size → peek v i = peek t i)
    (same : ∀ i, i < t.size → g.atIndex i = i) : Renames g t v := by
  constructor <;> intro i p <;> rw [same _ p]
  · exact Nat.lt_of_lt_of_le p le
  · rw [Head.fixed _ (m.ordered i) (fun _ q => same _ (Nat.lt_trans q p)),hd,e _ p]; rfl
  · rw [fv,e _ p]; rfl
  · rw [fr,e _ p]; rfl

theorem move_expr (m : Maps) (r : Row) (p : r.expr ≠ .bad) :
    (r.expr.fields.move m r).expr = r.expr.rename m.node := by
  cases r
  unfold Row.expr at p
  split at p
  · contradiction
  rename_i a
  simp only [Row.expr,Fields.move,Place.address,IndexMap.same] at *
  split at p <;> try contradiction
  all_goals try (split at p <;> try contradiction)
  all_goals simp_all [Head.fields,Head.rename]

end OathKernel
