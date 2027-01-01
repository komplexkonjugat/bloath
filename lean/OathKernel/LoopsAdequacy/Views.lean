import OathKernel.LoopsAdequacy.Recursion
import Oath.BIR.Generic.ImmutableExecution

/- A read-only body has one initial path and a recovered visit path.
   The caller and its scalar dependency are selected from the same
   decoded image. Only the visit path can demand a smaller continuation. -/
namespace OathKernel.LoopsAdequacy
open Oath.BIR Oath.BIR.Generic
open Immutable (Arg Inputs Callee Body)

set_option backward.match.sparseCases false

namespace View

structure Spec where
  selection : Selection
  params : List Ty
  result : Ty
  domain : Inputs → Bool
  limit : Inputs → Nat
  condition : Inputs → Bool
  reference : Inputs → Nat

def Spec.safe (s : Spec) (xs : Inputs) := xs.all Arg.valid && s.domain xs
def Spec.exactAt (s : Spec) (xs : Inputs) := s.safe xs && s.condition xs
def Spec.post (s : Spec) (xs : Inputs) (n : Nat) :=
  n ≤ s.limit xs ∧ (s.condition xs = true → n = s.reference xs)
def Spec.required (s : Spec) (xs : Inputs) := xs.map Arg.ty = s.params ∧ s.safe xs = true

-- A scalar helper must satisfy the complete two-operand contract,
-- including denial, at the recovered leaf path.
def LeafRule : Callee → Prop
  | .absent => True
  | .linked _ _ t _ => ∀ x y, x < 2^32 → y < 2^32 →
    (x < y → ∃ n, Immutable.leafRun t x y = .returned n ∧ Mean x y n) ∧
    (y ≤ x → Immutable.leafRun t x y = .denied)

structure Link (src : Image) (r : Immutable.Request) (p : Immutable.Image) (a : Callee) (b : Body) : Prop where
  decoded : Immutable.decode src.bytes = some p
  target : src.name = r.name
  name : p.main.name = r.name
  leaf : a.name = r.leaf
  selected : a.Selected p
  rule : LeafRule a
  recovered : Immutable.recover p a.id = some b

variable {src : Image} {r : Immutable.Request} {p : Immutable.Image} {a : Callee} {b : Body}
  {s : Spec} {depth : Inputs → Nat}

theorem Link.helper (h : Link src r p a b) :
    a.Verified p ∧ Immutable.Implements p a.id a.run := by
  have selected := h.selected
  have rule := h.rule
  cases a with
  | absent => exact ⟨selected,by intro _; nofun⟩
  | linked j q t _ =>
    obtain ⟨lookup,read⟩ := selected
    refine ⟨⟨lookup,?_⟩,Immutable.leaf_implements read⟩
    intro x y hx hy
    obtain ⟨yes,no⟩ := rule x y hx hy
    refine ⟨yes,no,?_⟩
    intro e ans
    obtain ⟨⟨_,_⟩,walk,closed⟩ := Option.bind_eq_some_iff.mp read
    unfold Immutable.leafRun at ans
    rw [← Recursion.close_sound (more := fun _ => .fault) closed] at ans
    exact Recursion.entry_sound walk rfl (Immutable.pair_repr hx hy).1 (fun _ bad => nomatch bad) ans

def visit (a : Callee) (b : Body) (xs : Inputs) (more : Loops.Resume) (v : Oath.BIR.Values) :=
  Immutable.observe (Immutable.views xs) a.run (Immutable.scalars xs) v more b.visit

def entry (a : Callee) (b : Body) (xs : Inputs) (more : Loops.Resume) :=
  Immutable.observe (Immutable.views xs) a.run (Immutable.scalars xs) emptyValues more b.initial

def Local (a : Callee) (b : Body) (xs : Inputs) (k : Nat) (post : Nat → Prop) :=
  Rank.Local (visit a b xs) (entry a b xs) k fun ans => ∃ n, ans = .returned n ∧ post n

def task (p : Immutable.Image) (a : Callee) (b : Body) (depth : Inputs → Nat)
    (required : Inputs → Prop) (post : Inputs → Nat → Prop) : Task Inputs where
  required := required
  depth := depth
  stage := fun xs => Rank.Stage (visit a b xs) (Loops.iterate (visit a b xs))
  result := fun xs => ∃ n, Immutable.returns p xs n ∧ post xs n

theorem Link.steps (h : Link src r p a b) {required : Inputs → Prop} {post : Inputs → Nat → Prop}
    (live : required r.witness) (rule : ∀ xs, required xs →
      Immutable.Total.eligible p xs ∧ Local a b xs (depth xs) (post xs)) :
    (task p a b depth required post).Steps := by
  refine ⟨⟨_,live⟩,fun _ _ => Rank.zero,fun _ _ _ => Rank.next (fun _ => rfl),?_⟩
  intro xs valid stage
  obtain ⟨⟨types,legal⟩,localRule⟩ := rule xs valid
  obtain ⟨n,ans,good⟩ := Rank.finish localRule stage
  exact ⟨n,Immutable.recover_sound (k := depth xs) h.recovered h.helper.2 types legal ans,good⟩

structure Proof (src : Image) (r : Immutable.Request) (p : Immutable.Image) (a : Callee) (b : Body)
    (s : Spec) (depth : Inputs → Nat) : Prop extends Link src r p a b where
  params : p.main.params = s.params
  result : p.main.result = s.result
  typed : r.witness.map Arg.ty = s.params
  live : s.exactAt r.witness = true
  localRule : ∀ xs, s.required xs → Local a b xs (depth xs) (s.post xs)

structure Adequate (s : Spec) (r : Immutable.Request) (p : Immutable.Image) : Prop where
  signature : p.main.name = r.name ∧ p.main.params = s.params ∧ p.main.result = s.result ∧
    r.witness.map Arg.ty = s.params ∧ ∃ a : Callee, a.name = r.leaf ∧ a.Verified p
  point : ∀ xs, xs.map Arg.ty = s.params → s.safe xs = true →
    ∃ n, Immutable.returns p xs n ∧ s.post xs n
  admitted : s.exactAt r.witness = true ∧ ∃ n, Immutable.returns p r.witness n ∧ s.post r.witness n

theorem Proof.steps (h : Proof src r p a b s depth) :
    (task p a b depth s.required s.post).Steps :=
  h.toLink.steps ⟨h.typed,(Bool.and_eq_true_iff.mp h.live).1⟩ fun xs valid =>
    ⟨⟨valid.1.trans h.params.symm,(Bool.and_eq_true_iff.mp valid.2).1⟩,h.localRule xs valid⟩

theorem Proof.of_runs (h : Proof src r p a b s depth)
    (runs : ∀ xs, s.required xs → (task p a b depth s.required s.post).result xs) :
    Adequate s r p :=
  ⟨⟨h.name,h.params,h.result,h.typed,a,h.leaf,h.helper.1⟩,
   fun xs ty safe => runs xs ⟨ty,safe⟩,
   h.live,runs _ ⟨h.typed,(Bool.and_eq_true_iff.mp h.live).1⟩⟩

-- A replacement may relocate the leaf id and encoded bindings. Compare
-- every resolved caller instruction including operands and origins.
def callerAction : Action → Action
  | .direct d w _ args _ => .direct d w 0 args []
  | op => op

def caller (p : Immutable.Image) :=
  (p.main.params,p.main.result,p.main.cut,p.code.filterMap fun (k,i) =>
    if k.definition = 0 then some (k,callerAction i.action,i.origin) else none)

structure Swap (s : Spec) (r t : Immutable.Request) (p q : Immutable.Image) : Prop where
  sameCaller : caller p = caller q
  left : Adequate s r p
  right : Adequate s t q
  substitute : ∀ xs, xs.map Arg.ty = s.params → s.safe xs = true →
    ∃ n, Immutable.returns p xs n ∧ Immutable.returns q xs n ∧ s.post xs n

-- Demand a common answer even where exactness gives no constraint.
-- The two visits have independent depths and independent helper bodies.
def agrees (s : Spec) (a a' : Callee) (b b' : Body) (left right : Inputs → Nat) :=
  ∀ xs, s.required xs → ∃ n,
    Local a b xs (left xs) (· = n) ∧ Local a' b' xs (right xs) (· = n)

theorem same_result (h : Proof src r p a b s depth) (req : s.required xs)
    (rule : Local a b xs (depth xs) (· = n)) (stage : (task p a b depth s.required s.post).stage xs (depth xs)) :
    Immutable.returns p xs n := by
  obtain ⟨_,ans,rfl⟩ := Rank.finish rule stage
  exact Immutable.recover_sound (k := depth xs) h.recovered h.helper.2
    (req.1.trans h.params.symm) (Bool.and_eq_true_iff.mp req.2).1 ans

-- Retain the checked stage for both uses, the postcondition and equality.
def withStage (t : Task Inputs) : Task Inputs :=
  {t with result := fun xs => t.result xs ∧ t.stage xs (t.depth xs)}

theorem retain {t : Task Inputs} (h : t.Steps) : (withStage t).Steps :=
  ⟨h.live,h.base,h.next,fun x req stage => ⟨h.finish x req stage,stage⟩⟩

end View

variable {src dst : Image} {p q : Immutable.Image} {r t : Immutable.Request} {a a' : Callee}
  {b b' : Body} {s : View.Spec} {left right : Inputs → Nat} {actual : Subject}

theorem native_immutable (h : View.Proof src r p a b s left)
    (ok : Replay .views (subject .views s.selection src) actual) :
    actual = subject .views s.selection src ∧ Immutable.decode src.bytes = some p ∧
      View.Adequate s r p :=
  ⟨ok.exact,h.decoded,h.of_runs (Task.sound h.steps ok)⟩

theorem native_immutable_pair (one : View.Proof src r p a b s left)
    (two : View.Proof dst t q a' b' s right)
    (linked : a.id.isSome ∧ a'.id.isSome ∧ View.caller p = View.caller q)
    (same : View.agrees s a a' b b' left right)
    (ok : Replay .views (subject .views s.selection src (some dst)) actual) :
    actual = subject .views s.selection src (some dst) ∧ Immutable.decode src.bytes = some p ∧
    Immutable.decode dst.bytes = some q ∧ View.Swap s r t p q := by
  obtain ⟨l,u⟩ := Task.paired (View.retain one.steps) (View.retain two.steps) ok
  have first := one.of_runs fun xs valid => (l xs valid).1
  have second := two.of_runs fun xs valid => (u xs valid).1
  refine ⟨ok.exact,one.decoded,two.decoded,linked.2.2,first,second,?_⟩
  intro xs ty safe
  have req : s.required xs := ⟨ty,safe⟩
  obtain ⟨n,x,y⟩ := same xs req
  have fin := View.same_result one req x (l xs req).2
  have also := View.same_result two req y (u xs req).2
  obtain ⟨_,run,post⟩ := first.point xs ty safe
  cases Execution.deterministic fin run
  exact ⟨n,fin,also,post⟩

theorem native_immutable_total {request : Selection} (h : View.Link src r p a b)
    (live : Immutable.Total.eligible p r.witness)
    (rule : ∀ xs, Immutable.Total.eligible p xs → View.Local a b xs (left xs) (fun _ => True))
    (ok : Replay .views (subject .views request src) actual) :
    actual = subject .views request src ∧ Immutable.decode src.bytes = some p ∧
    Immutable.Total.Adequate r p := by
  have runs := Task.sound (h.steps (depth := left) (post := fun _ _ => True)
    live fun xs valid => ⟨valid,rule xs valid⟩) ok
  have all (xs) (valid : Immutable.Total.eligible p xs) : ∃ n, Immutable.returns p xs n := by
    obtain ⟨n,fin,_⟩ := runs xs valid
    exact ⟨n,fin⟩
  exact ⟨ok.exact,h.decoded,⟨h.name,a,h.leaf,h.helper.1⟩,all,live,all _ live⟩

namespace View
open Expressiveness

def words (xs : List Nat) := Collections.encode (xs.map Collections.unary)

theorem lookup (get : V31.nth xs i = some n) :
    Collections.nth (words xs) i = some (Collections.unary n) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons _ _ ih =>
    cases i with
    | zero => cases get; exact Collections.nth_zero _ _
    | succ i => exact ih (i := i) get

-- A write outside a borrowed interval preserves both its representation
-- and the read at every index in the interval.
theorem slice_frame (get : V31.nth xs i = some n) (inside : lo ≤ i ∧ i < hi)
    (update : Collections.update (words xs) j v = some ys) (outside : j < lo ∨ hi ≤ j) :
    Collections.slice ys lo hi = Collections.slice (words xs) lo hi ∧
    Collections.nth (Collections.slice ys lo hi) (i-lo) = some (Collections.unary n) := by
  have same := Collections.slice_frame update outside
  refine ⟨same,?_⟩
  rw [same,Collections.nth_slice,Nat.add_sub_of_le inside.1,ite_eq_left inside.2,lookup get]

-- Relate the exact register and slot read by the decoded instruction
-- to the value in the sequence. A successful read must satisfy both the
-- instruction-specific guard and the actual slice length.
theorem read {m : Immutable.Main} {index : Loops.Word} {guard : Bounds}
    (frame : Loops.Agrees m.layout x store f u) (live : Immutable.Borrowed m xs u)
    (op : Immutable.effect m target f (.read d i reg extent bounds) =
      some (dstReg,.read j index guard))
    (ok : Immutable.Effect.eval xs call x store (.read j index guard) = some n) :
    let k := index.eval x store
    d = dstReg ∧ i = j ∧ guard = bounds ∧ Generic.word u reg = some k ∧ k < 2^64 ∧
    permits k bounds = true ∧ k < (xs i).length ∧ sliceWord (xs i) k = n ∧ n < 2^32 ∧
    Collections.nth (words (xs i)) k = some (Collections.unary n) ∧
    Immutable.Borrowed m xs (write u d n) ∧
    ∀ loc, loc ≠ .reg d → (write u d n).frame.get loc = u.frame.get loc := by
  obtain ⟨rfl,rfl,slot,arg,rfl⟩ := Immutable.read_operands op
  obtain ⟨small,operand⟩ := frame.num arg
  rw [Immutable.Effect.eval] at ok
  split at ok
  · next permitted =>
    obtain ⟨lt,eq,fit⟩ := Immutable.load_word (live _ _ slot).2.1 ok
    exact ⟨rfl,rfl,rfl,operand,small,permitted,lt,eq,fit,lookup ok,live.write d n,
      (write_frame u d n).2.2.2.2.2⟩
  · contradiction

theorem untouched (live : Immutable.Borrowed m xs u) (safe : Immutable.immutable m op = true)
    (step : Loops.Stable op u v) (slot : V31.nth m.params j = some (.view extent)) :
    v.frame.get (.slot j) = u.frame.get (.slot j) ∧
      v.frame.get (.slot j) = some (.slice 32 (xs j)) := by
  have after := (live.stable safe step j extent slot).1
  exact ⟨after.trans (live j extent slot).1.symm,after⟩

-- Counterexamples use an actual packet trace. A mismatch requires the
-- exactness condition and the consumer's independently computed value.
-- A trap anywhere in the safety domain is already a contradiction.
def conflict (s : Spec) (xs : Inputs) : Failure → Prop
  | .trap .. => s.safe xs = true
  | .mismatch want got => s.exactAt xs = true ∧ want = s.reference xs ∧
    want ≠ got ∧ want < 2^s.result.width ∧ got < 2^s.result.width

theorem conflict_sound {failure : Failure} (h : conflict s xs failure) :
    s.safe xs = true ∧ ∀ n, s.post xs n → failure.outcome ≠ .normal n := by
  cases failure with
  | trap => exact ⟨h,by intro n _; nofun⟩
  | mismatch =>
    obtain ⟨inside,value,wrong,_⟩ := h
    obtain ⟨safe,test⟩ := Bool.and_eq_true_iff.mp inside
    refine ⟨safe,?_⟩
    intro n post same
    exact wrong (value.trans ((post.2 test).symm.trans (Outcome.normal.inj same).symm))

def observed (code : Code) (out : Outcome) (i : Config) :=
  ∃ e, Execution code i e ∧ Immutable.outcome e = some out

def trace (p : Immutable.Image) (xs : Inputs) (out : Outcome) (steps : Nat) : Task Config where
  required := fun i => i = Immutable.start xs
  depth := fun _ => steps
  stage := fun _ k => ∀ j, Immutable.runSteps p.code k j = some out → observed p.code out j
  result := observed p.code out

theorem trace_steps (run : Immutable.runSteps p.code steps (Immutable.start xs) = some out) :
    (trace p xs out steps).Steps := by
  refine ⟨⟨_,rfl⟩,?_,?_,?_⟩
  · rintro _ _ ⟨ctl,w⟩ ok
    cases ctl with
    | stop => exact ⟨_,.done,ok⟩
    | run => contradiction
  · rintro _ _ k ih ⟨ctl,w⟩ ok
    cases ctl with
    | stop => exact ⟨_,.done,ok⟩
    | run u =>
      rw [Immutable.runSteps] at ok
      cases move : (dispatch p.code (.run u,w) : Packets.Op (.run u)) <;> rw [move] at ok
      · obtain ⟨e,tail,eq⟩ := ih _ ok
        exact ⟨e,.tick move tail,eq⟩
      all_goals contradiction
  · rintro _ rfl ih
    exact ih _ run

structure Counter (src : Image) (r : Immutable.Request) (s : Spec) (p : Immutable.Image)
    (failure : Failure) (steps : Nat) : Prop where
  decoded : Immutable.decode src.bytes = some p
  target : src.name = r.name
  name : p.main.name = r.name
  leaves : p.leaves.map (·.2.name) = r.leaf.toList
  params : p.main.params = s.params
  result : p.main.result = s.result
  typed : r.witness.map Arg.ty = s.params
  wrong : conflict s r.witness failure
  run : Immutable.runSteps p.code steps (Immutable.start r.witness) = some failure.outcome

-- Quantify over all positive attempts on these bytes, including another
-- admission witness, another depth and another recovered closure.
def Rejected (s : Spec) (src : Image) :=
  ∀ r p a b depth actual, ¬ (Proof src r p a b s depth ∧
    Replay .views (subject .views s.selection src) actual)

theorem reject (dec : Immutable.decode src.bytes = some p) (inside : s.required xs)
    (fin : Execution p.code (Immutable.start xs) e)
    (bad : ∀ n, s.post xs n → e ≠ .returned (.word n)) : Rejected s src := by
  rintro _ _ _ _ _ _ ⟨h,ok⟩
  obtain ⟨_,read,adequate⟩ := native_immutable h ok
  cases Option.some.inj (dec.symm.trans read)
  obtain ⟨n,done,post⟩ := adequate.point xs inside.1 inside.2
  exact bad n post (Execution.deterministic done fin)

end View

theorem native_immutable_counter {failure : Failure} (h : View.Counter src r s p failure steps)
    (ok : Replay .views (subject .views s.selection src) actual) :
    actual = subject .views s.selection src ∧
    (∃ e, Immutable.decode src.bytes = some p ∧ s.safe r.witness = true ∧
      Execution p.code (Immutable.start r.witness) e ∧ Immutable.outcome e = some failure.outcome ∧
      ∀ n, s.post r.witness n → failure.outcome ≠ .normal n) ∧ View.Rejected s src := by
  obtain ⟨safe,wrong⟩ := View.conflict_sound h.wrong
  obtain ⟨e,fin,value⟩ := Task.sound (View.trace_steps h.run) ok _ rfl
  refine ⟨ok.exact,⟨e,h.decoded,safe,fin,value,wrong⟩,
    View.reject h.decoded ⟨h.typed,safe⟩ fin ?_⟩
  rintro n post rfl
  exact wrong n post (Option.some.inj value.symm)

theorem native_immutable_refuse_trap {fault : Immutable.AttributedTrap}
    (dec : Immutable.decode src.bytes = some p) (inside : s.required xs)
    (hit : Immutable.runTrap p.code fault steps (Immutable.start xs) = true) :
    (∃ z w, Reachable p.code (Immutable.start xs) (.stop z fault.exit,w) ∧
      fault.atStop p.code z = true) ∧ View.Rejected s src := by
  obtain ⟨fin,stop⟩ := Immutable.runTrap_sound hit .start
  refine ⟨stop,View.reject dec inside fin ?_⟩
  cases fault <;> intro _ _ <;> nofun

end OathKernel.LoopsAdequacy
