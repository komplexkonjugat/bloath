import OathKernel.Oracles

/- The transition test uses no satisfaction query. It only inspects the
   top connective, computes a data route and checks entries of a finite
   list. Here are both the first-order code and decidability arguments. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Tree

variable {F : Operator} {f g h v : Tree → Tree} {d : Tree → Bool} {p : Predicate}

theorem Graph.requestAt (s : Bool) (a : Graph f) (b : Graph g) :
    Graph (fun t => OathKernel.requestAt s (f t) (g t)) :=
  (Graph.constant (signTag s)).pair (a.pair b)

theorem Describes.asserts (s : Bool) (h : Describes 0 F) :
    Describes 0 (fun p t => Asserts s (F p t)) := by
  cases s
  · exact h.imp .bot
  exact h

theorem Describes.byBit {G : Bool → Operator}
    (u : Describes 0 (fun _ t => d t = true)) (t : ∀ b, Describes 0 (G b)) :
    Describes 0 (fun p x => G (d x) p x) := by
  apply ((u.and (t true)).or ((u.imp .bot).and (t false))).congr
  intro p x
  cases d x <;> simp

theorem polarity_code (x : Routed f) :
    Describes 0 (fun _ t => polarity (f t) = true) :=
  (Describes.eq x.left .nil).congr (by simp only [polarity,decide_eq_true_eq,iff_self,implies_true])

theorem readPair_code (b : Bool) :
    Describes 0 (fun p t => readPair b p t.left t.right) := by
  have x := Routed.input.left.right.right
  have y := Routed.input.right.right.right
  have req := Describes.eq (n := 0) Routed.input.left.right.left (.constant oracleCode)
  have other := Describes.eq (n := 0) Routed.input.right.right.left (.constant oracleCode)
  have test : Describes 0 (fun _ t => supplied b t.left.right.right = true) := by
    cases b
    · exact Describes.one.congr (by intro _ _; exact ⟨fun _ => rfl,fun _ => True.intro⟩)
    exact (Describes.eq x.left (.constant (key 1))).congr
      (by intro _ _; exact decide_eq_true_iff.symm)
  have src : Routed (fun t => sourceAt b t.left.right.right) := by
    cases b
    · exact x
    exact x.right
  have u := polarity_code Routed.input.left
  have v := polarity_code Routed.input.right
  have read := Describes.byBit (G := fun s p t => Asserts s (p (sourceAt b t.left.right.right)))
    u (fun s => Describes.asserts s (.pull .read src))
  have same := (u.iff v).congr (G := fun _ t => polarity t.left = polarity t.right)
    (fun _ _ => Bool.eq_iff_iff.symm)
  exact req.imp ((test.imp read).and (other.imp ((Describes.eq x y).imp same)))

def TurnCode (f : Tree → Tree → Predicate) :=
  Describes 0 (fun _ t => f t t.right.left t.right.right)

theorem TurnCode.cond {a b : Tree → Tree → Predicate}
    (x : Routed f) (y : Routed g) (u : TurnCode a) (v : TurnCode b) :
    TurnCode (fun t => if f t = g t then a t else b t) := by
  have test := Describes.eq (n := 0) x y
  apply ((test.and u).or ((test.imp .bot).and v)).congr
  intro p t
  by_cases e : f t = g t <;> simp [e]

theorem pair_code (b : Bool) (u : Graph f) (v : Graph g) :
    TurnCode (fun t => PairRule b (f t) (g t)) := by
  cases b
  · exact (Graph.input.right.right.same u).or (Graph.input.right.right.same v)
  exact Graph.input.right.right.same (Graph.input.right.left.select u v)

theorem binder_code (b s : Bool) (u : Graph f) (v : Graph g) :
    TurnCode (fun t => BinderRule b s (f t) (g t)) := by
  have witness : Graph (fun t => if b then t.right.left else t.right.right.right.right.left) := by
    cases b
    · exact Graph.input.right.right.right.right.left
    exact Graph.input.right.left
  exact Graph.input.right.right.same (Graph.requestAt s u (witness.pair v))

theorem binary_code (s : Bool) (op : Routed f) (c : Graph g) (d : Graph h) (x : Graph v) :
    TurnCode (fun t => BinaryRule s (f t) (g t) (h t) (v t)) := by
  have l := Graph.requestAt s c x
  have r := Graph.requestAt s d x
  have addr : TurnCode (fun t _ y => y = requestAt s (h t) (route (g t) (v t))) :=
    Graph.input.right.right.same (Graph.requestAt s d (c.route x))
  have fail : TurnCode (fun _ _ _ => s = false) := by
    cases s
    · exact Describes.one.congr (by simp)
    exact Describes.bot.congr (by simp)
  exact TurnCode.cond op (.constant (key 0)) (pair_code s l r)
    (.cond op (.constant (key 1)) (pair_code (!s) l r)
    (.cond op (.constant (key 2)) (pair_code (!s) (Graph.requestAt (!s) c x) r)
    (.cond op (.constant (key 3)) (binder_code s s c x)
    (.cond op (.constant (key 4)) (binder_code (!s) s c x)
    (.cond op (.constant (key 5)) addr fail)))))

theorem signed_code (s : Bool) (a : Routed f) (b : Routed g) :
    TurnCode (fun t => expandSigned s (f t) (g t)) := by
  have terminal : TurnCode (fun t _ _ => TerminalRule s (f t) (g t)) :=
    (Describes.eq a (.constant oracleCode)).or
      (Describes.asserts s ((Describes.eq a (.constant (.fork (key 0) .nil))).and (.eq b.left b.right)))
  exact TurnCode.cond a.right .nil terminal
    (binary_code _ a.left a.right.left.graph a.right.right.graph b.graph)

theorem signed_elementary (b : Bool) : FirstOrderBoard (signedBoard b) := by
  apply tasks_elementary (R := fun _ => expand) (readPair_code b)
  exact Describes.byBit (G := fun s _ t =>
    expandSigned s t.left.right.left t.left.right.right t.right.left t.right.right)
    (polarity_code Routed.input.left)
    (fun s => signed_code s Routed.input.left.right.left Routed.input.left.right.right)

def decideSigned (u a y : Tree) : Decidable (expand u a y) := by
  unfold expand expandSigned
  split
  · unfold TerminalRule Asserts
    split <;> infer_instance
  unfold BinaryRule
  split
  · unfold PairRule; split <;> infer_instance
  split
  · unfold PairRule; split <;> infer_instance
  split
  · unfold PairRule; split <;> infer_instance
  split
  · unfold BinderRule; infer_instance
  split
  · unfold BinderRule; infer_instance
  split <;> infer_instance

def decidePair (test : ∀ x, Decidable (p x)) (b : Bool) (u v : Tree) :
    Decidable (readPair b p u v) := by
  letI := test (sourceAt b u.right.right)
  unfold readPair Asserts
  split <;> infer_instance

theorem signed_listed (a : ∀ x, Decidable (p x)) (b : Bool) :
    Listed (enumeratedSystem (signedBoard b p) trees trees) :=
  enumerated_listed (tasks_test (decidePair a b) decideSigned) _ _

def launch (b : Bool) (f : Tree → Tree) : Operator := fun p x =>
  Answers (enumeratedSystem (signedBoard b p) trees trees) (entryPoint (singletonTask (f x)))

theorem launch_native (b : Bool) (e : Graph f) : Native true 1 1 (launch b f) :=
  game_native (signed_elementary b) (e.pair .nil)

theorem launch_exact (b s : Bool) (c x : Tree → Tree) (p : Predicate) (t : Tree) :
    launch b (fun y => requestAt s (c y) (x y)) p t ↔ signedWin b p s (c t) (x t) :=
  (binary_universal ..).2

theorem reject_native : Native true 1 1 rejectCode := by
  have u := launch_native false (Graph.requestAt false .input .input)
  have e : launch false (fun y => requestAt false y y) = rejectCode :=
    op_ext (fun p t => launch_exact false false id id p t)
  rwa [e] at u

end OathKernel
