import Oath.Source.Scalar.Values

/- A local holds an immutable value, including both references of an
   application. Reassigning the slot leaves earlier references intact.
   Keep that sharing when comparing, counting and interpreting values. -/
namespace Oath.Source.Sharing
set_option backward.match.sparseCases false

variable {α β : Type}

-- One bucket per potential operand, rounded to a prime. Store the full
-- keys so two addresses in the same bucket never trigger a tree walk.
private abbrev Table (α : Type) := Array (List α)
private def buckets := 4099
private def emptyTable : Table α := Array.replicate buckets []
private def bucket (t : Table α) (key : Nat) := t.getD (key % buckets) []
private def put (t : Table α) (key : Nat) (item : α) := t.modify (key % buckets) (item :: ·)

-- Pointers can affect the work, never the answer. Keep the table local
-- to a continuation whose result is either an exact value or a decision.
private def address [Subsingleton β] (v : α) (k : Nat → β) : β :=
  withPtrAddr v (fun i => k i.toNat) fun _ _ => Subsingleton.elim _ _

structure Pair (α : Type) where
  i : Nat
  j : Nat
  left : α
  right : α
  equal : left = right

abbrev Pairs (α : Type) := Array (List (Pair α))
def emptyPairs : Pairs α := emptyTable

private def Pair.matchesAt (p : Pair α) (confirm : DecidableEq α) (i j : Nat)
    (v w : α) : Option (PLift (v = w)) :=
  if p.i == i && p.j == j then
    match confirm v p.left, confirm w p.right with
    | .isTrue l,.isTrue r => some ⟨l.trans (p.equal.trans r.symm)⟩
    | _,_ => none
  else none

-- A comparison can revisit a pair even if the graphs have no common
-- allocation. Keep both objects alive and check identity on matching
-- full addresses. On a miss the caller descends with the same table.
-- A negative decision ends the comparison, so only store successes.
def reuse [Subsingleton β] (confirm : DecidableEq α) (v w : α) (c : Pairs α)
    (done : Decidable (v = w) → Pairs α → β)
    (miss : (Decidable (v = w) → Pairs α → β) → β) : β :=
  address v fun i => address w fun j =>
    if i == j then done (confirm v w) c else
    let key := i + 257*j
    match (bucket c key).findSome? (·.matchesAt confirm i j v w) with
    | some eq => done (.isTrue eq.down) c
    | none => miss fun d t =>
      match d with
      | .isTrue h => done d (put t key ⟨i,j,v,w,h⟩)
      | .isFalse _ => done d t

end Oath.Source.Sharing

namespace Oath.Source.Scalar.Value
open Sharing
set_option backward.match.sparseCases false
variable {α β : Type}

private def confirm (v w : Value) : Decidable (v = w) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) v w fun _ => inferInstance

private def compare [Subsingleton β] (v w : Value) (c : Pairs Value)
    (done : Decidable (v = w) → Pairs Value → β) : β :=
  reuse confirm v w c done fun finish =>
    match v,w with
    | .app op a b,.app k x y =>
      if h : op = k then
        compare a x c fun l c =>
          match l with
          | .isFalse ne => finish (.isFalse fun eq => ne (app.inj eq).2.1) c
          | .isTrue l => compare b y c fun r c =>
            match r with
            | .isFalse ne => finish (.isFalse fun eq => ne (app.inj eq).2.2) c
            | .isTrue r => finish (.isTrue (by rw [h,l,r])) c
      else finish (.isFalse fun eq => h (app.inj eq).1) c
    | _,_ => done inferInstance c
termination_by structural v

def same (v w : Value) : Decidable (v = w) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) v w fun _ =>
    compare v w emptyPairs fun d _ => d

@[csimp] theorem same_eq : instDecidableEqValue = same := by
  funext v w
  exact Subsingleton.elim _ _

private abbrev Exact (a : α) := {y // y = a}

private instance (a : α) : Subsingleton (Exact a) :=
  ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩

private structure Entry (f : Value → α) where
  key : Nat
  node : Value
  result : Exact (f node)

private def Entry.read {f : Value → α} (e : Entry f) (key : Nat) (v : Value) :
    Option (Exact (f v)) :=
  if e.key == key then
    match confirm v e.node with
    | .isTrue eq => some (eq.symm ▸ e.result)
    | .isFalse _ => none
  else none

-- Every entry carries its equation to the original reading. Thread the
-- table through both subtrees with a fixed environment and path facts.
private def visit [Subsingleton β] (f : Value → α) (step : Op → Value → Value → α → α → α)
    (law : ∀ op a b, step op a b (f a) (f b) = f (.app op a b))
    (v : Value) (c : Table (Entry f)) (done : Exact (f v) → Table (Entry f) → β) : β :=
  address v fun key =>
    match (bucket c key).findSome? (·.read key v) with
    | some t => done t c
    | none =>
      let save := fun (t : Exact (f v)) c => done t (put c key ⟨key,v,t⟩)
      match hv : v with
      | .app op a b =>
        visit f step law a c fun x c =>
          visit f step law b c fun y c =>
            save ⟨step op a b x.val y.val,by rw [x.property,y.property,law,hv]⟩ c
      | u => done ⟨f u,rfl⟩ c
termination_by structural v

def shared (f : Value → α) (step : Op → Value → Value → α → α → α)
    (law : ∀ op a b, step op a b (f a) (f b) = f (.app op a b)) (v : Value) :=
  (visit (β := Exact (f v)) f step law v emptyTable fun t _ => t).val

theorem shared_eq (f : Value → α) (step : Op → Value → Value → α → α → α)
    (law : ∀ op a b, step op a b (f a) (f b) = f (.app op a b)) :
    f = shared f step law := by
  funext v
  exact (visit (β := Exact (f v)) f step law v emptyTable fun t _ => t).property.symm

-- The node budget counts structurally distinct operands, including
-- leaves. Keep the specification independent of keys and allocation.
def collect (v : Value) (seen : List Value) : List Value :=
  if seen.any (fun w => decide (v = w)) then seen else
    match v with
    | .app _ a b => v :: b.collect (a.collect seen)
    | _ => v :: seen

-- Compute a content key once per allocation, then use equality only
-- within a matching key. Equal subgraphs can be allocated separately.
private inductive Mark where
  | leaf (v : Value) (key : Nat)
  | branch (v : Value) (key : Nat) (left right : Mark)

private def Mark.key : Mark → Nat
  | .leaf _ h | .branch _ h .. => h

private def join (op : Op) (a b : Value) (x y : Mark) : Mark :=
  let tag := match op with
    | .checked _ k => k.ctorIdx
    | .binary _ k => 16 + k.ctorIdx
    | .complement .. => 32
    | .cast .. => 33
  .branch (.app op a b) ((257*x.key + 65537*y.key + tag) % 2147483647) x y

private def mark : Value → Mark
  | .arg t i => .leaf (.arg t i) (2*i)
  | .lit t n => .leaf (.lit t n) (2*n+1)
  | .app op a b => join op a b (mark a) (mark b)

private def marked := shared mark join (fun _ _ _ => rfl)

@[csimp] theorem mark_shared : mark = marked := shared_eq ..

private abbrev Seen := Table (Nat × Value)

private def seenAt (t : Seen) (key : Nat) (v : Value) :=
  (bucket t key).any fun (h,w) => h == key && decide (v = w)

private def gather (m : Mark) (t : Seen) (vs : List Value) : Seen × List Value :=
  match m with
  | .leaf v h => if seenAt t h v then (t,vs) else (put t h (h,v),v::vs)
  | .branch v h a b =>
    if seenAt t h v then (t,vs) else
      let (t,vs) := gather a t vs
      let (t,vs) := gather b t vs
      (put t h (h,v),v::vs)

private def insert (v : Value) (t : Seen) :=
  let k := (mark v).key
  put t k (k,v)

-- The index must answer exactly the membership questions of the
-- specification, including for collisions and nonempty initial lists.
private def Covers (t : Seen) (vs : List Value) :=
  t.size = buckets ∧ ∀ v, seenAt t (mark v).key v = vs.any (fun w => decide (v = w))

private theorem indexed (t : Seen) (k : Nat) :
    bucket t k = t[k % buckets]?.getD [] := Array.getD_getElem?.symm

private theorem Covers.add (h : Covers t vs) (v : Value) : Covers (insert v t) (v::vs) := by
  refine ⟨(Array.size_modify ..).trans h.1,fun w => ?_⟩
  rw [List.any_cons,← h.2]
  have size : (mark w).key % buckets < t.size := h.1.symm ▸ Nat.mod_lt _ (by decide)
  simp only [seenAt,insert,put,indexed,Array.getElem?_modify,Array.getElem?_eq_getElem size]
  cases decEq ((mark v).key % buckets) ((mark w).key % buckets) with
  | isTrue same =>
    rw [ite_eq_left same,Option.map_some,Option.getD_some,List.any_cons]
    cases decEq w v with
    | isTrue eq =>
      subst w
      rw [show ((v.mark.key,v).fst == v.mark.key) = true from Nat.beq_refl _,Bool.true_and,Option.getD_some]
    | isFalse ne => rw [decide_eq_false ne,Bool.and_false,Option.getD_some]
  | isFalse same =>
    have ne : w ≠ v := fun eq => same (by rw [eq])
    rw [ite_eq_right same,decide_eq_false ne,Bool.false_or]

private theorem initialized (vs : List Value) : Covers (vs.foldr insert emptyTable) vs := by
  induction vs with
  | nil =>
    refine ⟨Array.size_replicate ..,fun w => ?_⟩
    simp only [List.foldr_nil,seenAt,indexed,emptyTable,Array.getElem?_replicate,
      Nat.mod_lt _ (by decide : 0 < buckets),ite_true,Option.getD_some,List.any_nil]
  | cons v _ ih => exact ih.add v

private theorem gathered (v : Value) (h : Covers t vs) :
    ∃ r, gather (mark v) t vs = (r,collect v vs) ∧ Covers r (collect v vs) := by
  induction v generalizing t vs with
  | arg ty i =>
    rw [collect.eq_def,← h.2,mark,gather]
    by_cases ok : seenAt t (2*i) (.arg ty i)
    · simp only [Mark.key,ok,ite_true]; exact ⟨_,rfl,h⟩
    · simp only [Mark.key,ok]; exact ⟨_,rfl,h.add (.arg ty i)⟩
  | lit ty i =>
    rw [collect.eq_def,← h.2,mark,gather]
    by_cases ok : seenAt t (2*i+1) (.lit ty i)
    · simp only [Mark.key,ok,ite_true]; exact ⟨_,rfl,h⟩
    · simp only [Mark.key,ok]; exact ⟨_,rfl,h.add (.lit ty i)⟩
  | app op a b ih jh =>
    let k := (mark (.app op a b)).key
    rw [collect,← h.2]
    rw [show mark (.app op a b) = .branch (.app op a b) k (mark a) (mark b) from rfl, gather]
    by_cases ok : seenAt t k (.app op a b)
    · simp only [Mark.key,ok,ite_true]; exact ⟨_,rfl,h⟩
    · simp only [Mark.key,ok]
      obtain ⟨_,x,hx⟩ := ih h
      obtain ⟨_,y,hy⟩ := jh hx
      rw [x,y]
      exact ⟨_,rfl,hy.add (.app op a b)⟩

def collectShared (v : Value) (seen : List Value) :=
  (gather (mark v) (seen.foldr insert emptyTable) seen).2

@[csimp] theorem collect_shared : collect = collectShared := by
  funext v seen
  obtain ⟨_,eq,_⟩ := gathered v (initialized seen)
  exact (congrArg Prod.snd eq).symm

private def evaluate (op : Op) (_ _ : Value) (a b : Nat) :=
  ((op.run a b).toOption.getD 0) % 2^op.output.width

def evalShared (x : Inputs) := shared (eval x) evaluate (fun _ _ _ => rfl)

@[csimp] theorem eval_shared : eval = evalShared := by
  funext x
  exact shared_eq ..

end Oath.Source.Scalar.Value

namespace Oath.Source.Scalar
open Value Sharing
set_option backward.match.sparseCases false

def Tree.eval (mode : BIR.Mode) (x : Inputs) : Tree → Option Outcome
  | .perform op a b k =>
    match op.run (a.eval x) (b.eval x) with
    | .error e => some (.trap e)
    | .ok _ => (k ()).eval mode x
  | .branch c y n => if c.eval x = 1 then (y ()).eval mode x else (n ()).eval mode x
  | .ret v => some (.returned (v.eval x))
  | .fail e => some (fault mode e)
  | .outside => none

-- A scalar invocation never changes x. Carry its operand table along
-- the selected path, still running every operation in order, even a
-- dead one that can trap.
private def Tree.run (mode : BIR.Mode) (x : Inputs) (t : Tree) (c : Table (Entry (Value.eval x))) :
    Exact (t.eval mode x) :=
  match t with
  | .perform op a b k =>
    visit (Value.eval x) evaluate (fun _ _ _ => rfl) a c fun l c =>
      visit (Value.eval x) evaluate (fun _ _ _ => rfl) b c fun r c =>
        match h : op.run l.val r.val with
        | .error e => ⟨some (.trap e),by rw [Tree.eval,← l.property,← r.property,h]⟩
        | .ok _ =>
          let u := (k ()).run mode x c
          ⟨u.val,by rw [Tree.eval,← l.property,← r.property,h]; exact u.property⟩
  | .branch a y n =>
    visit (Value.eval x) evaluate (fun _ _ _ => rfl) a c fun l c =>
      if h : l.val = 1 then
        let u := (y ()).run mode x c
        ⟨u.val,by rw [Tree.eval,← l.property,ite_eq_left h]; exact u.property⟩
      else
        let u := (n ()).run mode x c
        ⟨u.val,by rw [Tree.eval,← l.property,ite_eq_right h]; exact u.property⟩
  | .ret v =>
    visit (Value.eval x) evaluate (fun _ _ _ => rfl) v c fun r _ =>
      ⟨some (.returned r.val),by rw [Tree.eval,r.property]⟩
  | .fail e => ⟨some (fault mode e),rfl⟩
  | .outside => ⟨none,rfl⟩
termination_by structural t

def Tree.evalShared (mode : BIR.Mode) (x : Inputs) (t : Tree) :=
  (t.run mode x emptyTable).val

@[csimp] theorem Tree.eval_shared : Tree.eval = Tree.evalShared := by
  funext mode x t
  exact (t.run mode x emptyTable).property.symm

end Oath.Source.Scalar
